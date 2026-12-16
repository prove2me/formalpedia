-- Prove2me | solution 1 for GlobalTheory.TraitLiftGen.isReduced_tensor_of_isIntegralClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:19:22.97718+00:00
-- url     : https://prove2.me/submissions/0a79ca0d-2ae3-4194-87fa-20ff9a33a0da

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormal
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionReducedOfJacobson
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrLiftEtaleStalk
import Theorems.hex_66.hex_9d.Thm_Formalism_DV_GaussP_algebraMap_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_c0.hex_1e.Thm_GlobalTheory_IsBig_of_pow
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_c0.hex_ec.Thm_GlobalTheory_ReducedAlg_isReduced_field_tensor
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b2.hex_ad.Thm_GlobalTheory_ThetaReal_algebraMap_injective
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.TraitLiftGen
namespace GlobalTheory.TraitLiftGen
theorem _root_.solution (A C O Ω : Type) [CommRing A] [CommRing C] [Algebra A C] [CommRing O]
    [IsDomain O] [Field Ω] [IsAlgClosed Ω] [Algebra A O] [Algebra O Ω] [Algebra A Ω] [IsScalarTower A O Ω]
    [IsIntegralClosure O A Ω] [IsReduced (O ⊗[A] C)] : IsReduced (Ω ⊗[A] C) := by
  have hinj : Function.Injective (algebraMap O Ω) := IsIntegralClosure.algebraMap_injective O A Ω
  haveI : FaithfulSMul O Ω := (faithfulSMul_iff_algebraMap_injective O Ω).2 hinj
  let L := FractionRing O
  letI : Algebra L Ω := FractionRing.liftAlgebra O Ω
  haveI : IsScalarTower O L Ω := FractionRing.isScalarTower_liftAlgebra O Ω
  haveI : IsScalarTower A L Ω := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A O L, ← IsScalarTower.algebraMap_apply O L Ω,
      ← IsScalarTower.algebraMap_apply A O Ω]
  haveI h3 : IsReduced (L ⊗[O] (O ⊗[A] C)) :=
    isReduced_of_injective _ (Localization.tensorRightAlgEquiv (nonZeroDivisors O) (O ⊗[A] C)).injective
  haveI h4 : IsReduced (L ⊗[A] C) :=
    isReduced_of_injective _ (Algebra.TensorProduct.cancelBaseChange A O O L C).symm.injective
  haveI : PerfectField L := by
    obtain ⟨p, hp⟩ := ExpChar.exists L
    have hp0 : 0 < p := expChar_pos L p
    haveI : PerfectRing L p := by
      refine PerfectRing.ofSurjective L p fun x => ?_
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) x
      have hb0 : algebraMap O L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap O Ω (a * b ^ (p - 1))) hp0
      have hzi : IsIntegral A z :=
        IsIntegral.of_pow hp0 (hz ▸ (IsIntegralClosure.isIntegral_iff (A := O)).2 ⟨_, rfl⟩)
      obtain ⟨y, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := O)).1 hzi
      have hz' : y ^ p = a * b ^ (p - 1) := hinj (by rw [map_pow, hz])
      refine ⟨algebraMap O L y / algebraMap O L b, ?_⟩
      rw [frobenius_def, div_pow, ← map_pow, hz', map_mul, map_pow]
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ', mul_div_mul_right _ _ (pow_ne_zero r hb0)]
    exact PerfectRing.toPerfectField L p
  haveI h5 : IsReduced (Ω ⊗[L] (L ⊗[A] C)) := GlobalTheory.ReducedAlg.isReduced_field_tensor Ω _
  exact isReduced_of_injective _ (Algebra.TensorProduct.cancelBaseChange A L L Ω C).symm.injective
end GlobalTheory.TraitLiftGen
