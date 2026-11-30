-- Prove2me | solution 1 for BN.vecMul_inv_Vvec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:22:28.813733+00:00
-- url     : https://prove2.me/submissions/e5ffcbe8-7443-4ac2-8d3f-68dd1daecd23

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Theorems.hex_75.hex_76.Thm_P2M_BN___transpose_430b6dd7e0bf
import Theorems.hex_7e.hex_df.Thm_P2M_BN___inv_mulVec_Vvec_8ffc8f7a85d4


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) :
    Vvec t q ᵥ* (𝒜 t q)⁻¹ = Pi.single 0 1 := by
  have hAT := 𝒜_transpose t q hq
  rw [show (𝒜 t q)⁻¹ = ((𝒜 t q)ᵀ)⁻¹ from congrArg (fun M ↦ M⁻¹) hAT.symm]
  rw [← transpose_nonsing_inv, vecMul_transpose, 𝒜_inv_mulVec_Vvec t q hq]
end BN
