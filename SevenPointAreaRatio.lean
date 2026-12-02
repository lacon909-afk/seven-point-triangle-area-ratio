import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SevenPointAreaRatio

/-- The two positive triangles on the outside of one side of a maximum
triangle cannot both exceed one third of its area. -/
theorem outer_triangles {a b dA dB : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hA : dA ≤ a*(1-b)) (hB : dB ≤ b*(1-a))
    (hA₀ : 1/3 < dA) (hB₀ : 1/3 < dB) : False := by
  have haP : a*(1-a) ≤ 1/4 := by nlinarith [sq_nonneg (a-1/2)]
  have hbP : b*(1-b) ≤ 1/4 := by nlinarith [sq_nonneg (b-1/2)]
  have hupper : dA*dB ≤ 1/16 := calc
    dA*dB ≤ (a*(1-b))*(b*(1-a)) :=
      mul_le_mul hA hB (by linarith) (mul_nonneg ha (sub_nonneg.mpr hb₁))
    _ = (a*(1-a))*(b*(1-b)) := by ring
    _ ≤ (1/4)*(1/4) := mul_le_mul haP hbP (mul_nonneg hb (sub_nonneg.mpr hb₁)) (by norm_num)
    _ = 1/16 := by norm_num
  have hlower : (1/3)*(1/3) < dA*dB :=
    (mul_le_mul_of_nonneg_left hB₀.le (by norm_num : 0 ≤ (1/3 : ℝ))).trans_lt
      (mul_lt_mul_of_pos_right hA₀ (by linarith))
  nlinarith only [hupper, hlower]

/-- Once the projective-coordinate secant is between 1 and v < 3/2,
the remaining triangle has less than a third of the maximum area. -/
theorem projective_area {d L v : ℝ} (hd₁ : d ≤ 1)
    (hL : 1 ≤ L) (hLv : L ≤ v) (hv : v < 3/2) :
    d*(1-L/v) < 1/3 := by
  have hv₀ : 0 < v := by linarith
  have hquot : 2/3 < L/v := (lt_div_iff₀ hv₀).mpr (by linarith)
  have hn : 0 ≤ 1-L/v :=
    sub_nonneg.mpr ((div_le_iff₀ hv₀).mpr (by simpa using hLv))
  calc
    d*(1-L/v) ≤ 1*(1-L/v) := mul_le_mul_of_nonneg_right hd₁ hn
    _ < 1/3 := by linarith

/-- Two parallel supporting triples cannot leave room for a seventh point
whose triangles all exceed the threshold. -/
theorem parallel_supports {T L M y : ℝ} (hT : 0 < T) (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hL : L ≤ T) (hM : M ≤ T)
    (hfirst : 2*T/3 < L*y) (hsecond : 2*T/3 < M*(1-y)) : False := by
  have hfirst' := mul_le_mul_of_nonneg_right hL hy
  have hsecond' := mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hy₁)
  nlinarith only [hT, hfirst, hsecond, hfirst', hsecond']

/-- Algebraic contradiction for two intersecting supporting lines.
The far endpoints are (1,0) and (0,1), the near endpoints are (a,0)
and (0,d), and the seventh point is (x,y). -/
theorem intersecting_supports {T a d x y : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hL : 1-a ≤ T) (hM : 1-d ≤ T)
    (hLd : 2*T/3 < (1-a)*d) (hLy : 2*T/3 < (1-a)*y)
    (hMa : 2*T/3 < (1-d)*a) (hMx : 2*T/3 < (1-d)*x)
    (hfar : x+y-1 ≤ T) : False := by
  have hthird {M z : ℝ} (hm : M ≤ T) (hz : 0 ≤ z) (h : 2*T/3 < M*z) : 2/3 < z := by
    have hh : T*(2/3) < T*z := by
      linarith only [h, mul_le_mul_of_nonneg_right hm hz]
    exact lt_of_mul_lt_mul_left hh hT.le
  have ha' := hthird hM ha hMa
  have hd' := hthird hL hd hLd
  have hx' := hthird hM hx hMx
  have hy' := hthird hL hy hLy
  have hx₂ : 2*T < x := by
    have hmul := mul_le_mul_of_nonneg_right (show 1-d ≤ 1/3 by linarith) hx
    linarith only [hmul, hMx]
  have hy₂ : 2*T < y := by
    have hmul := mul_le_mul_of_nonneg_right (show 1-a ≤ 1/3 by linarith) hy
    linarith only [hmul, hLy]
  linarith only [hfar, hx', hy', hx₂, hy₂]

def extremalPoints (i : Fin 7) : ℤ × ℤ :=
  if i.val < 4 then (i.val, 0) else ((i.val : ℤ)-4, 1)

def doubleArea (a b c : ℤ × ℤ) : ℕ :=
  ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)).natAbs

/-- Exact two-row construction with least positive doubled area 1 and
largest doubled area 3. -/
theorem extremal_areas :
    (∀ i j k : Fin 7, doubleArea (extremalPoints i) (extremalPoints j) (extremalPoints k) ≤ 3) ∧
    doubleArea (extremalPoints 0) (extremalPoints 1) (extremalPoints 4) = 1 ∧
    doubleArea (extremalPoints 0) (extremalPoints 3) (extremalPoints 4) = 3 := by
  decide

end SevenPointAreaRatio

#print axioms SevenPointAreaRatio.outer_triangles
#print axioms SevenPointAreaRatio.projective_area
#print axioms SevenPointAreaRatio.parallel_supports
#print axioms SevenPointAreaRatio.intersecting_supports
#print axioms SevenPointAreaRatio.extremal_areas
