-- Prove2me | solution 2 for GlobalTheory.LoopC.GenericMean.orth_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:09:43.632481+00:00
-- url     : https://prove2.me/submissions/59508fd0-96f8-47e6-bc73-67c887d6211f

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesBoundedDetLeSum
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPowLeCardFlagQuotientStatement
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentBookkeepingDivisorSumLeStatement
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberRootDiscFactorLeHHZStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_2f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CntClLeEncardMul
import Theorems.hex_ed.hex_53.Thm_GlobalTheory_LoopC_GenericMean_det_index
import Theorems.hex_27.hex_11.Thm_GlobalTheory_LoopC_GenericMean_le_finrank_orth
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b3.hex_6b.Thm_Formalism_MainNotions_finrank_hS
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_dc.hex_e2.Thm_GlobalTheory_ClearingDenominatorsInOrder_main
import Theorems.hex_30.hex_ac.Thm_GlobalTheory_DegCnt_FixDisc_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_13.hex_27.Thm_GlobalTheory_LoopC_Base_main
import Theorems.hex_b4.hex_d7.Thm_GlobalTheory_LoopC_DetCard_main
import Theorems.hex_43.hex_31.Thm_GlobalTheory_LoopC_FrCount_main
import Theorems.hex_97.hex_b3.Thm_GlobalTheory_LoopC_FrameDet_main
import Theorems.hex_87.hex_d6.Thm_GlobalTheory_LoopC_FrameDiff_mem_orth_iff
import Theorems.hex_0b.hex_72.Thm_GlobalTheory_LoopC_GramSize_main
import Theorems.hex_4b.hex_b5.Thm_GlobalTheory_LoopC_Lifts_main
import Theorems.hex_21.hex_f1.Thm_GlobalTheory_LoopC_Partner_UUE_eq
import Theorems.hex_51.hex_83.Thm_GlobalTheory_LoopC_Partner_UU_le
import Theorems.hex_c4.hex_44.Thm_GlobalTheory_LoopC_Partner_det_seen_le
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_LoopC_Partner_finrank_orth_le
import Theorems.hex_75.hex_76.Thm_GlobalTheory_LoopC_Partner_frame_mem_of_XS
import Theorems.hex_23.hex_9e.Thm_GlobalTheory_LoopC_Partner_rk_seen
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_LoopC_Partner_seen_le_L0X
import Theorems.hex_95.hex_20.Thm_GlobalTheory_LoopC_Partner_sup_inf_orth
import Theorems.hex_9f.hex_6e.Thm_GlobalTheory_LoopC_PerpDisc_main
import Theorems.hex_79.hex_99.Thm_GlobalTheory_LoopC_RowSplit_main
import Theorems.hex_a9.hex_f2.Thm_GlobalTheory_LoopC_SizeQ_main
import Theorems.hex_2d.hex_3f.Thm_GlobalTheory_LoopC_SubCount_main
import Theorems.hex_b9.hex_c4.Thm_GlobalTheory_LoopC_TermsOver_main
import Theorems.hex_2b.hex_53.Thm_GlobalTheory_LoopC_WMem_main
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_7c.hex_86.Thm_GlobalTheory_Mass_DetAgree_span_inf_eq
import Theorems.hex_70.hex_4e.Thm_GlobalTheory_Mass_DetNat_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_63.hex_38.Thm_GlobalTheory_Mass_FiniteClasses_of_le
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_6c.hex_83.Thm_GlobalTheory_SpanInfEq_main
import Theorems.hex_8a.hex_e1.Thm_GlobalTheory_SpanInfEq_span_inf_eq
import Theorems.hex_d8.hex_6e.Thm_GlobalTheory_T_norm_pow_le_card_flag_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GenericMean
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.GenericMean
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D) (hs : Stand D u u')
    (hb : IsBase D u F0) (hΛ : IsRowLat D F0 Λ) (F' : FlagU D u') (hF' : IsTermF D Λ (lf D F0) F') :
    seen D (lf D F0) (Thp Λ (lf D F0) F') ≤ L0X D Λ (lf D F0) ∧
      rkW D (seen D (lf D F0) (Thp Λ (lf D F0) F')) = D.R.k - 1 ∧
      detW D (seen D (lf D F0) (Thp Λ (lf D F0) F')) ≤ G0 Λ (gS D) (lf D F0) F' := by
  obtain ⟨hW, -, hpd, b4, b5, -⟩ := Base.main D u u' F0 Λ hs hb hΛ
  obtain ⟨-, ⟨hL, hu, hl, -⟩, hX⟩ := id hΛ
  obtain ⟨⟨hl', had, hG⟩, hc', hX'⟩ := hF'
  have hF := Partner.frame_mem_of_XS (lf D F0) hl hX
  have hF' := Partner.frame_mem_of_XS F' hl' hX'
  have n1 := Partner.UUE_eq (lf D F0) F' hl hl' hF hF'
  have n2 : UUE Λ (lf D F0) F' ⊓ orth (hS D) (UUE Λ (lf D F0) F') = ⊥ := by
    rw [n1]; exact Partner.sup_inf_orth F0 F'.fl hG
  have n3 : finrank D.host.E (Hp Λ (lf D F0) F') = D.R.k - 1 := by
    have a1 := Partner.finrank_orth_le F0 F'.fl hG (Nat.cast_ne_zero.2 hs.2.1.ne_zero)
      (Nat.cast_ne_zero.2 hs.2.2.1.ne_zero)
    have a2 := le_finrank_orth F0 F'.fl
    have a3 := Formalism.MainNotions.finrank_hS D
    rw [Hp, n1]
    change finrank D.host.E (orth (VS D) (F0.Xplus ⊔ F'.fl.Xplus)) = _
    change finrank D.host.E (VS D).V = _ at a3
    omega
  have hXp : Xplus (lf D F0) ≤ UUE Λ (lf D F0) F' := n1 ▸ le_sup_left
  have hH : Hp Λ (lf D F0) F' ≤ orth (hS D) (Xplus (lf D F0)) := fun x hx =>
    (Formalism.MainNotions.mem_orth_iff _ _).2 fun y hy => (Formalism.MainNotions.mem_orth_iff _ _).1 hx y (hXp hy)
  have hle := Partner.UU_le (lf D F0) F' hl hl'
  have hsp : spanE (hS D) (BLat Λ (lf D F0) F') = UUE Λ (lf D F0) F' := GlobalTheory.Mass.DetAgree.span_inf_eq Λ hL _
  have d1 := Partner.det_seen_le (lf D F0) hL hu hW hpd ⟨b4, b5⟩ (BLat Λ (lf D F0) F') inf_le_left
    (hsp ▸ hXp) (hsp ▸ n2)
  rw [hsp] at d1
  obtain ⟨g1, g2⟩ := det_index (hS D).hT D.sp.cm.cmUnram (hS D).herm (BLat Λ (lf D F0) F') (UU Λ (lf D F0) F')
    (hL.fg.of_le inf_le_left)
    (fun x hx y hy => (Formalism.HermitianLatticesTheory.dualBasic_mem_dual _ _ _).1 (hu.ge hy.1) x hx.1)
    (fun x hx => ⟨hle hx, Submodule.subset_span hx⟩) hsp.symm (fun x hx H =>
      (Submodule.mem_bot _).1 (n2.le ⟨hsp.le hx, (Formalism.MainNotions.mem_orth_iff _ _).2 fun y hy => H y (hsp.ge hy)⟩))
  have hg : gS D ≠ 0 := mul_ne_zero hs.2.2.2.2.2.2.2.1.ne_zero hs.2.2.2.2.2.2.2.2.1.ne_zero
  have hB := GlobalTheory.T.norm_pow_le_card_flag_quotient _ (hS D) _ Λ (gS D) _ _ (lf D F0) F' hg hl hl' hF hF' hc' had hG
    (Nat.finite_of_card_ne_zero g1)
  refine ⟨Partner.seen_le_L0X _ _ hH, (Partner.rk_seen _ hL hW _ hH ?_).trans n3, d1.trans ?_⟩
  · rw [eq_bot_iff, ← n2, inf_comm]
    exact inf_le_inf (le_sup_left.trans hXp) le_rfl
  · have hN : 0 < NE (E := D.host.E) (gS D) ^ (D.R.rS + 1) := by
      unfold NE
      have : (0 : ℝ) < gS D := Nat.cast_pos.2 (Nat.pos_of_ne_zero hg)
      positivity
    rw [G0, le_div_iff₀ hN, NG, latDet, latDet, g2]
    exact mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
end GlobalTheory.LoopC.GenericMean
