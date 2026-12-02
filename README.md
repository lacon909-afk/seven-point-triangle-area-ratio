# 平面七点的三角形面积比

任取七个不全共线的平面点，最大三角形面积至少是最小正三角形面积的三倍。两条平行线上分别放四个和三个等距点可以取等。这给出了 Erdős–Purdy–Straus 1982 年面积比猜想的七点情形。[原论文](https://users.renyi.hu/~p_erdos/1982-09.pdf#page=1)

杜家堡 1995 年已经证明，在任意三点不共线的条件下，七点的面积比严格大于四。本稿证明适用于允许共线三点的配置。近邻的 Yang–Zeng 七点 Heilbronn 问题把面积为零的三角形也计入最小值。[杜家堡论文题录](https://www.cqvip.com/journal/96922X/151316) · [Yang–Zeng 1995](https://doi.org/10.1007/978-1-4613-3557-3_14)

- [研究短稿 PDF](SevenPointAreaRatio.pdf)
- [Lean 源码](SevenPointAreaRatio.lean)
- [XeLaTeX 源码](SevenPointAreaRatio.tex)

Lean 核验了两条支撑线的终局不等式、外侧三角形面积乘积、射影坐标余量及整数取等构造。凸包与射影归约在短稿中证明。本项目记录七点情形的证明，首创性仍待核实。

## 复现

在已配置 Lean 4.21.0 及 Mathlib v4.21.0 的 Lake 项目内运行下列命令，把路径换成实际的绝对路径。

```sh
lake env lean --trust=0 -DwarningAsError=true /path/to/SevenPointAreaRatio.lean
```

短稿由 XeLaTeX 编译两次，字体为 TeX Gyre Pagella、SimSun 和 Microsoft YaHei。
