-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.A.char_eq_one_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:03:23.594416+00:00
-- url     : https://prove2.me/submissions/0f569e28-4dcf-406d-8b07-b5a4276562f7

import Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NormChar
import Theorems.hex_9e.hex_34.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_A_exists_galois_quotient_of_ideleNorm_eq_one_quadratic
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_da.hex_34.Thm_GroundTheory_Global_mem_range_norm_iff_diagonal_mem_range_ideleNorm_of_finrank_eq_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.A
local notation "𝔸[" K "]" => AdeleRing (𝓞 K) K
variable {E : Type} [Field E] [NumberField E]
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.A
theorem _root_.solution (hE : Module.finrank ℚ E = 2) (ψ : HChar E)
    (h : ∀ (c : E ≃ₐ[ℚ] E) (z : IdeleGroup E), ψ.1 (c • z) = ψ.1 z) (z : IdeleGroup E) (q : ℚˣ)
    (hz : ideleNorm ℚ E z = IdeleGroup.diagonal ℚ q) : ψ.1 z = 1 := by
  obtain ⟨e, he⟩ := (mem_range_norm_iff_diagonal_mem_range_ideleNorm_of_finrank_eq_two hE q).2 ⟨z, hz⟩
  have h1 : ideleNorm ℚ E (z * (IdeleGroup.diagonal E e)⁻¹) = 1 := by
    rw [map_mul, map_inv, ideleNorm_diagonal, he, hz, mul_inv_cancel]
  obtain ⟨c, y, hy⟩ := exists_galois_quotient_of_ideleNorm_eq_one_quadratic hE _ h1
  have h2 : ψ.1 (IdeleGroup.diagonal E e) = 1 := ψ.2.2 e
  have h3 : ψ.1 z = ψ.1 (z * (IdeleGroup.diagonal E e)⁻¹) := by
    rw [map_mul, map_inv, h2, inv_one, mul_one]
  rw [h3, hy, map_mul, map_inv, h, mul_inv_cancel]
end UpperTheory.ConvolutionTheory.RankTwoDescent.A
