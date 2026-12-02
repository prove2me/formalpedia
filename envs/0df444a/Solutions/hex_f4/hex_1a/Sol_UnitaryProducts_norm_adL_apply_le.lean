-- Prove2me | solution 1 for UnitaryProducts.norm_adL_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:15:19.97402+00:00
-- url     : https://prove2.me/submissions/5e0069af-2c3d-4911-b65f-be31597dc597

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (H E : 𝕄) (c : ℂ) : ‖adL H E‖ ≤ 2 * ‖H - c • 1‖ * ‖E‖ := by
  have hshift : adL H E = (H - c • 1) * E - E * (H - c • 1) := by
    rw [adL_apply, sub_mul, mul_sub, smul_one_mul, mul_smul_one]
    abel
  rw [hshift]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le (H - c • 1) E, norm_mul_le E (H - c • 1)]
end UnitaryProducts
