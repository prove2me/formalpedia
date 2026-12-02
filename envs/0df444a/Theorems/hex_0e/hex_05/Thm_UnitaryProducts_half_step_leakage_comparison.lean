-- Prove2me | Theorems.hex_0e.hex_05.Thm_UnitaryProducts_half_step_leakage_comparison
-- name    : UnitaryProducts.half_step_leakage_comparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:12.463434+00:00
-- url     : https://prove2.me/theorems/0e0544b4-b1e2-537b-bb86-04f94bf5fae5
-- title:
--   Unitary Products: half step leakage comparison
-- statement:
--   **Half-step phases preserve endpoint leakage.**  For Hermitian `H₀`, `H₁` and orthogonal
--   projectors `P`, `Q` commuting with them, the leakages of any `W` and `U` differ by at most the
--   distance from `W` to `e^{iH₁/2} U e^{-iH₀/2}`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/UnitaryGenerators.lean#L30-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/UnitaryGenerators.lean#L30-L45

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Definitions.hex_6f.hex_69.Def_UnitaryProducts_Evolution_UnitaryGenerators
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.half_step_leakage_comparison {H₀ H₁ P Q : 𝕄}
    (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P H₀) (hQc : Commute Q H₁) (W U : 𝕄) :
    |‖(1 - Q) * W * P‖ - ‖(1 - Q) * U * P‖|
      ≤ ‖W - evol H₁ (-(1 / 2)) * U * evol H₀ (1 / 2)‖ := by sorry
