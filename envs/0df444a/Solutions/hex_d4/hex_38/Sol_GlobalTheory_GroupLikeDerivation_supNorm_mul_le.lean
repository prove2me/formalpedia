-- Prove2me | solution 1 for GlobalTheory.GroupLikeDerivation.supNorm_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:10:52.186755+00:00
-- url     : https://prove2.me/submissions/fe0d3f59-6a57-4dd7-a465-3e0a4626ff12

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Theorems.hex_a8.hex_8e.Thm_GlobalTheory_GroupLikeDerivation_le_supNorm
import Theorems.hex_f5.hex_70.Thm_GlobalTheory_GroupLikeDerivation_supNorm_le
import Theorems.hex_b8.hex_55.Thm_GlobalTheory_GroupLikeDerivation_supNorm_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {M : Type} [AddCommGroup M] [Module ↥(intO C) M]
namespace GlobalTheory.GroupLikeDerivation
theorem _root_.solution [Module.Finite ↥(intO C) M] [Coalgebra ↥(intO C) M]
    (f g : WithConv (M →ₗ[↥(intO C)] C)) : supNorm (f * g) ≤ supNorm f * supNorm g := by
  refine supNorm_le fun m => ?_
  have h := (Coalgebra.Repr.arbitrary ↥(intO C) m).convMul_apply f g
  rw [h]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (le_supNorm f _) (le_supNorm g _) (norm_nonneg _) (supNorm_nonneg _)
end GlobalTheory.GroupLikeDerivation
