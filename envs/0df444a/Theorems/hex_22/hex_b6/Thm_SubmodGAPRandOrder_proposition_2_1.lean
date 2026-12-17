-- Prove2me | Theorems.hex_22.hex_b6.Thm_SubmodGAPRandOrder_proposition_2_1
-- name    : SubmodGAPRandOrder.proposition_2_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:53:21.216547+00:00
-- url     : https://prove2.me/theorems/22b6ec0b-5c39-5ca7-a1be-44d3e5f224a4
-- title:
--   Proposition 2.1 — F(x) ≤ F(y) + Σ_{e: x_e > y_e} F(x_e 1_e | y) for smooth monotone submodular F
-- statement:
--   Let $E$ be a finite set and $F:[0,1]^E\to\mathbb R$ a smooth monotone submodular function. Then for every $x,y\in[0,1]^E$,
--   $$F(x)\le F(y)+\sum_{e\in E:\,x_e>y_e}F(x_e\cdot\mathbf 1_e\mid y).$$
--
--   Differences from the source:
--   - encoding: F : [0,1]^E → ℝ → F : ℝ^E → ℝ with every condition and the claim on the closed cube; reason: Lean convention; values outside the cube are never used
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Proposition 2.1, p. 6

import Mathlib
import Definitions.hex_dd.hex_d5.Def_SubmodGAPRandOrder_SmoothSubmodular

namespace SubmodGAPRandOrder

/-- **Proposition 2.1** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Proposition 2.1, p. 6). Let `F : [0,1]^E → ℝ` be a smooth
monotone submodular function. Then for every `x, y ∈ [0,1]^E`,
`F(x) ≤ F(y) + ∑_{e ∈ E : x_e > y_e} F(x_e · 1_e | y)`.

**Formalization Note.** `E` is any finite type (possibly empty). Smooth monotone submodular is
`IsSmoothMonotoneSubmodular` (C² on the closed cube with within-cube derivatives, nonnegative first
and nonpositive second partials there); `F(z | y) = F(z ∨ y) − F(y)` is `contMarginal F z y`, and
`x_e · 1_e` is `x e • Pi.single e 1`. -/
theorem proposition_2_1 {E : Type} [Fintype E] [DecidableEq E] (F : (E → ℝ) → ℝ)
    (hF : IsSmoothMonotoneSubmodular F) (x y : E → ℝ)
    (hx : x ∈ Set.Icc (0 : E → ℝ) 1) (hy : y ∈ Set.Icc (0 : E → ℝ) 1) :
    F x ≤ F y + ∑ e ∈ Finset.univ.filter (fun e => y e < x e),
      contMarginal F (x e • Pi.single e (1 : ℝ)) y := by sorry

end SubmodGAPRandOrder
