-- Prove2me | Theorems.hex_24.hex_98.Thm_AutobidInapprox_irrational_equilibrium_value
-- name    : AutobidInapprox.irrational_equilibrium_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:53:57.467044+00:00
-- url     : https://prove2.me/theorems/2498fbfb-ebac-5b86-959a-67f77a30961d
-- title:
--   Irrational benchmark: every equilibrium has welfare $=$ revenue $=(5+\sqrt5)/2$
-- statement:
--   The computational problem (3) of the paper asks for an autobidding equilibrium whose liquid welfare, or revenue, is within a factor $\rho$ of $\mathrm{OPT}$, the best value attained by an equilibrium. This theorem shows that $\mathrm{OPT}$ itself can be irrational on an instance with rational data, which complements footnote 5.
--
--   Consider the plain instance with two autobidders, three items, multiplier cap $M=4$, and values
--   $$v=\begin{pmatrix}1&1&0\\0&2&1\end{pmatrix}.$$
--   Every autobidding equilibrium $(\boldsymbol m,\boldsymbol x)$ of this instance satisfies
--   $$\mathrm{LWel}(\boldsymbol x)=\mathrm{Revenue}(\boldsymbol m,\boldsymbol x)=\frac{5+\sqrt5}{2},$$
--   and this number is irrational. The optimal allocation has welfare $4$, so here the equilibrium loses a factor $8/(5+\sqrt5)\approx1.106$.
--
--   Since all equilibria have this value, the welfare-optimal and revenue-optimal equilibrium benchmarks $\mathrm{OPT}$ are both irrational. Any exact algorithm must therefore represent irrational quantities, which is why the paper's hardness results concern approximation factors $\rho$.
--
--   **Formalization Note** The liquid welfare is `Instance.welfare` (budgets are infinite) and the revenue is `Instance.revenue`, the total second-price payment $\sum_{i,j}x_{ij}p_{ij}$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 9, footnote 5 (citing Filos-Ratsikas et al. 2024), objective (3) (p. 9) and Definition 2.1; the concrete instance is ours

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

namespace AutobidInapprox

/-- **The optimal equilibrium welfare can be irrational** (arXiv:2602.09110v1, p. 9: footnote 5 and
objective (3)). In the plain instance with values `v = ((1,1,0),(0,2,1))` and `M = 4`, every
autobidding equilibrium has liquid welfare and revenue both equal to the irrational number
`(5+√5)/2`; hence the benchmark `OPT` of (3), for welfare and for revenue, is irrational. -/
theorem irrational_equilibrium_value (m : Fin 2 → ℝ) (x : Fin 2 → Fin 3 → ℝ)
    (heq : (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).IsEquilibrium m x) :
    (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).welfare x = (5 + √5) / 2 ∧
    (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).revenue m x = (5 + √5) / 2 ∧ Irrational ((5 + √5) / 2) := by
  sorry

end AutobidInapprox
