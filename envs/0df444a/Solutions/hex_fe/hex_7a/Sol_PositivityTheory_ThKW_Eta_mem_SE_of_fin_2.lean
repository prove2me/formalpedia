-- Prove2me | solution 2 for PositivityTheory.ThKW.Eta.mem_SE_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:12.312687+00:00
-- url     : https://prove2.me/submissions/72a22788-fe53-4640-9c88-dae9bbb45dd5

import Mathlib
import Definitions.hex_17.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_EtaDef
import Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_24.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAtStatement
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInertStatement
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
import Theorems.hex_e3.hex_be.Thm_PositivityTheory_ThKW_Eta_inf_j
import Theorems.hex_cc.hex_f8.Thm_PositivityTheory_ThKW_Eta_fin_j
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_73.hex_b6.Thm_GlobalTheory_FockCompare_RealChart_adele_tensor_ext
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_b8.hex_33.Thm_GlobalTheory_HeckeExtend_AtInf_mem_CE_of_atInf
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_SplitDetCharF_adele_tensor_ext
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.Eta
theorem _root_.solution {z : AF F ⊗[F] E} (hz : finPartF F E z ∈ intAEF F E) : z ∈ SE F E := by
  have h1 : ∀ y ∈ intAEF F E, ∃ s ∈ SE F E, finPartF F E s = y := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨a, ha, x, rfl⟩ := hg
      refine ⟨_, AddSubgroup.subset_closure ⟨pairA F 0 a, ⟨a, ha, by rw [one_smul]; rfl⟩, x, rfl⟩, ?_⟩
      rw [map_mul, fin_j]
      show (a ⊗ₜ[F] (1 : E)) * ((1 : Af F) ⊗ₜ[F] (x : E)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, h1, rfl⟩ := hx
      obtain ⟨t, h2, rfl⟩ := hy
      exact ⟨s + t, add_mem h1 h2, map_add _ _ _⟩
    | neg x _ hx =>
      obtain ⟨s, h1, rfl⟩ := hx
      exact ⟨-s, neg_mem h1, map_neg _ _⟩
  obtain ⟨s, hs, e⟩ := h1 _ hz
  have h2 : At (evI F) (z - s) := by
    intro u hu
    have hu1 : u.1 = 0 := (map_eq_zero_iff _ (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective).1 hu
    rw [Algebra.smul_def]
    refine adele_tensor_ext _ ?_ ?_
    · rw [map_mul, inf_j, hu1, TensorProduct.zero_tmul, zero_mul]
    · rw [map_mul, map_sub, e, sub_self, mul_zero]
  obtain ⟨t, ht, e2⟩ := mem_CE.1 (mem_CE_of_atInf F E 1 one_pos _ h2)
  rw [one_smul] at e2
  rw [← sub_add_cancel z s, ← e2]
  exact add_mem ht hs
end PositivityTheory.ThKW.Eta
