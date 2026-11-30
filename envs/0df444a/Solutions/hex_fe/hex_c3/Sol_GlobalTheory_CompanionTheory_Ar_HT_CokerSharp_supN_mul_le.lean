-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.CokerSharp.supN_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:11.209365+00:00
-- url     : https://prove2.me/submissions/2f49910e-4c04-41ea-a3ec-ce432ddc80e8

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Theorems.hex_1c.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_HT_CokerSharp_le_supN
import Theorems.hex_e2.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_HT_CokerSharp_supN_le
import Theorems.hex_cc.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_HT_CokerSharp_supN_nonneg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_GroupLikeDerivation_exists_isGroupLikeElem
import Theorems.hex_b8.hex_f0.Thm_GlobalTheory_GroupLikeDerivation_inlHom_mul_inrHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDiv
open GlobalTheory.GroupLikeDerivation (extProd extProd_tmul inlHom inrHom mulHom extendHom inlHom_mul_inrHom
  exists_isGroupLikeElem)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {O : Type} [CommRing O] [Algebra O C] {M : Type} [AddCommGroup M] [Module O M]
namespace GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
theorem _root_.solution (h1 : ∀ o : O, ‖algebraMap O C o‖ ≤ 1) [Module.Finite O M] [Coalgebra O M]
    (f g : WithConv (M →ₗ[O] C)) : supN (f * g) ≤ supN f * supN g := by
  refine supN_le fun m => ?_
  have h := (Coalgebra.Repr.arbitrary O m).convMul_apply f g
  rw [h]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (supN_nonneg _) (supN_nonneg _)) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (le_supN h1 f _) (le_supN h1 g _) (norm_nonneg _) (supN_nonneg _)
end GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
