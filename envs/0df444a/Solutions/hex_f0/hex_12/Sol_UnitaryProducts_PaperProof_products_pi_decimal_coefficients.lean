-- Prove2me | solution 1 for UnitaryProducts.PaperProof.products_pi_decimal_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:20:51.666884+00:00
-- url     : https://prove2.me/submissions/0c6016dd-6a35-468b-b9cf-5368d2585d6b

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
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    2 * (1 / (2 * π) - 1 / π ^ 2) < (116 / 1000 : ℝ) ∧
    1 / 24 + 1 / π ^ 2 < (143 / 1000 : ℝ) ∧
    5 / (8 * π) - 1 / (4 * π ^ 2) - 4 / π ^ 3 + 1 / 64 < (61 / 1000 : ℝ) := by
  have hlo : (10000 / 31416 : ℝ) ≤ 1 / π := by
    apply (le_div_iff₀ pi_pos).mpr
    linarith [Real.pi_lt_d4]
  have hhi : 1 / π ≤ (10000 / 31415 : ℝ) := by
    apply (div_le_iff₀ pi_pos).mpr
    linarith [Real.pi_gt_d4]
  have hsqlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000 / 31416) hlo 2
  have hsqhi := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / π) hhi 2
  have hcubelo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000 / 31416) hlo 3
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * (1 / (2 * π) - 1 / π ^ 2) = 1 / π - 2 * (1 / π) ^ 2 by ring]
    linarith
  · rw [show 1 / π ^ 2 = (1 / π) ^ 2 by ring]
    linarith
  · rw [show 5 / (8 * π) - 1 / (4 * π ^ 2) - 4 / π ^ 3 + 1 / 64 =
        5 / 8 * (1 / π) - 1 / 4 * (1 / π) ^ 2 - 4 * (1 / π) ^ 3 + 1 / 64 by ring]
    linarith
end UnitaryProducts.PaperProof
