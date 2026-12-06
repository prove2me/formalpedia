-- Prove2me | Theorems.hex_24.hex_70.Thm_OpenProblems_QEDE018_WindowCount_windowBound_eventually_le
-- name    : OpenProblems.QEDE018.WindowCount.windowBound_eventually_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:30:00.648488+00:00
-- url     : https://prove2.me/theorems/24703de5-9105-584c-b9ba-ba2bee72348d
-- title:
--   The window bound vanishes in the subcritical regime
-- statement:
--   Let $P_m=(m+1)^{2\lfloor\sqrt m\rfloor}$ (an upper bound for the number of partitions of $m$). For a radius $R\ge1$ put $M=(2R+1)^2$, $\eta=\log M/R$ and $D_m=\lfloor\eta m\rfloor$; the *stratum weight* is $$\operatorname{st}(\lambda,c,m,D,e)=P_m\,\lambda^m\bigl((8m)^{17}c^2\bigr)^D\Bigl(\frac{(8m)^{12}}{\sqrt c}\Bigr)^e,$$ and the *window bound* is $$W(\lambda,c,R)=\sum_{m=1}^{M}\Bigl(\mathbf 1_{D_m\ge1}\sum_{e=0}^{4m}\operatorname{st}(\lambda,c,m,D_m,e)+\sum_{e=2}^{4m}\operatorname{st}(\lambda,c,m,0,e)\Bigr).$$ Finally $\operatorname{radius}(c)=\lceil c^{1/100}\rceil$.
--
--   For $0<\lambda<1$ and every $\delta>0$ there is $c_0$ such that for all $c\ge c_0$
--   $$W\bigl(\lambda,c,\operatorname{radius}(c)\bigr)\le\delta.$$
--
--   This is a purely numerical estimate: $P_m$ is subexponential, $\eta\log c\to0$, and $(8m)^{12}/\sqrt c\to0$ uniformly for $m\le M$.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
theorem windowBound_eventually_le (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → windowBound l c (radius c) ≤ δ := by sorry
end OpenProblems.QEDE018.WindowCount
