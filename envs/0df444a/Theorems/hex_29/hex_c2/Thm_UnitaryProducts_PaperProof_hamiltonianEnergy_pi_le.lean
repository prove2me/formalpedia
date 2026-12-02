-- Prove2me | Theorems.hex_29.hex_c2.Thm_UnitaryProducts_PaperProof_hamiltonianEnergy_pi_le
-- name    : UnitaryProducts.PaperProof.hamiltonianEnergy_pi_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:26.188841+00:00
-- url     : https://prove2.me/theorems/29c2f489-66b5-5ad7-8c22-d85e74a9ad5c
-- title:
--   Paper Proof: hamiltonian Energy pi le
-- statement:
--   **Fact B.1** (`fact:pi`): the three exact width-pi values and the
--   Hamiltonian energy bound with the stated decimal coefficients.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesPi.lean#L112-L126
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesPi.lean#L112-L126

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.hamiltonianEnergy_pi_le (H Hd : ℝ → 𝕄) {L : ℝ}
    (hder : HasLipschitzDerivative H Hd L) :
    cellConstant π = 1 / (2 * π) - 1 / π ^ 2 ∧
    frameMult π = 1 / π ^ 2 ∧
    deriv frameMult π = 1 / (4 * π) - 2 / π ^ 3 ∧
    hamiltonianEnergy π L H ≤ (116 / 1000 : ℝ) * unitSupNorm Hd +
      (143 / 1000 : ℝ) * L + (61 / 1000 : ℝ) * unitSupNorm Hd ^ 2 := by sorry
