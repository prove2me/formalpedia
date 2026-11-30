-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.column_bound_of_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:24:51.023446+00:00
-- url     : https://prove2.me/submissions/535b4159-08a7-482f-934c-a3f6ba0133cc

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_6d.hex_63.Thm_Formalism_MainNotions_BridgeLemma_rho_eq
import Theorems.hex_94.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_local_norm_nonneg_alt
import Theorems.hex_66.hex_98.Thm_Formalism_MainNotions_BridgeLemma_good_of_kind
import Theorems.hex_a5.hex_80.Thm_Formalism_MainNotions_BridgeLemma_phiA_nonneg
import Theorems.hex_68.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_good_abstract
import Theorems.hex_57.hex_27.Thm_Formalism_MainNotions_BridgeLemma_dom_abstract
import Theorems.hex_b4.hex_71.Thm_Formalism_MainNotions_BridgeLemma_summ_abstract
import Theorems.hex_57.hex_0c.Thm_Formalism_MainNotions_BridgeLemma_form_abstract
import Theorems.hex_18.hex_40.Thm_Formalism_MainNotions_BridgeLemma_Dmin_top_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Finset
open scoped ComplexOrder
variable (D) (large₂ : SizeData₂ D) (X : TermTie D) (Cw : ℝ) (Y : ∀ u u', LoopTie D large₂ X u u' Cw) (Z : TermLocs D X)
  (cN : D.what₂.Word → D.what₂.Word → ℝ) (Vm : ValMap D.R.k D.R.rS)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (h : ColumnDecomposition D large₂ X Cw Y Vm) : ColumnDominationBound D large₂ X Cw Y Z cN Vm := by
  intro u u' hne hT hT' f hf δ M hA hmd hG2 hcnt ϖ Dsup hϖ hD0 hDb L Kd hL hPSD hK cW hcW hid
  obtain ⟨ι, hι, c0, hsupp, hdom, hsum, hform⟩ := h u u' hne hT hT' f hf
  have hρ : L.ρ = rhoReal D := rho_eq hL
  rw [hρ] at hid ⊢
  obtain ⟨n, hn⟩ : ∃ n : Point D.host.E (D.R.rS + 1) → ℝ,
      n = fun h => ptWeightG D (rhoReal D) (Tr D u) (Tr D u') h.1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Point D.host.E (D.R.rS + 1) → ℝ, e = fun w => (Real.sqrt cW * Real.sqrt (n w))⁻¹ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ι → Point D.host.E (D.R.rS + 1) → ℂ, c = fun ρ w => c0 ρ w * ((e w : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc' : ∀ ρ w, c ρ w = c0 ρ w * ((e w : ℝ) : ℂ) := fun ρ w => by rw [hc]
  have he' : ∀ w, e w = (Real.sqrt cW * Real.sqrt (n w))⁻¹ := fun w => by rw [he]
  have hn' : ∀ w : Point D.host.E (D.R.rS + 1), n w = ptWeightG D (rhoReal D) (Tr D u) (Tr D u') w.1 := fun w => by rw [hn]
  have hc0 : ∀ ρ w, c0 ρ w = 0 → c ρ w = 0 := fun ρ w h0 => by rw [hc', h0, zero_mul]
  have hA1 : ∀ ρ w, c ρ w * ((Real.sqrt (n w) : ℝ) : ℂ) = c0 ρ w * (((Real.sqrt cW)⁻¹ : ℝ) : ℂ) := by
    intro ρ w
    by_cases h0 : c0 ρ w = 0
    · rw [hc0 ρ w h0, h0, zero_mul, zero_mul]
    · have hn0 : 0 < Real.sqrt (n w) := Real.sqrt_pos.2 (by rw [hn' w]; exact (hsupp ρ w h0).2.2)
      rw [hc', he' w, mul_assoc, ← Complex.ofReal_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one]
  have hde : ∀ ρ w, c0 ρ w ≠ 0 →
      (Real.sqrt (n0 (cN u u') (D.mem u).A.T (D.mem u').A.T w) * phiA δ M (D.mem u).A.T (D.mem u').A.T w)⁻¹ = e w := by
    intro ρ w hw
    have e1 := congrArg Real.sqrt (hid w (hsupp ρ w hw).2.1)
    rw [Real.sqrt_mul (local_norm_nonneg_alt hcnt.1.le _ _ _), Real.sqrt_sq (phiA_nonneg δ M _ _ _), Real.sqrt_mul hcW.le] at e1
    rw [he' w, hn' w, e1]
  have hKe : ∀ p q, Kd.K (D.R.rS + 1) p q = (Dsup : ℂ) * KtopG M δ (D.mem u).A.T (D.mem u').A.T p q /
      ((phiA δ M (D.mem u).A.T (D.mem u').A.T p * phiA δ M (D.mem u).A.T (D.mem u').A.T q : ℝ) : ℂ) := by
    intro p q
    rw [hK]
    simp [KA, Kglob]
  have hmix : ∀ p q, Gpt (D.mem u).A.T (D.mem u').A.T p ≠ 0 → ¬ Gpt (D.mem u).A.T (D.mem u').A.T q ≠ 0 →
      Kd.K (D.R.rS + 1) p q = 0 ∧ Kd.K (D.R.rS + 1) q p = 0 := by
    intro p q hp hq
    have hk : kind p ≠ kind q := fun hk => hq (good_of_kind Dmin_top_ne _ _ hk hp)
    rw [hKe, hKe]
    unfold KtopG
    rw [if_neg hk, if_neg (Ne.symm hk)]
    simp
  have hbad : ∀ ρ w, ¬ Gpt (D.mem u).A.T (D.mem u').A.T w ≠ 0 → c ρ w = 0 := fun ρ w hw =>
    hc0 ρ w (by_contra fun h0 => hw (hsupp ρ w h0).1)
  refine ⟨ι, hι, c, ⟨fun R => ?_, fun ρ => ?_⟩, ?_⟩
  · exact dom_abstract (fun w => Gpt (D.mem u).A.T (D.mem u').A.T w ≠ 0) _ c R hbad hmix hPSD
      (good_abstract (fun w => Gpt (D.mem u).A.T (D.mem u').A.T w ≠ 0) _
        (KtopG M δ (D.mem u).A.T (D.mem u').A.T) (Kgs D.s u u') c0 c R Dsup
        (n0 (cN u u') (D.mem u).A.T (D.mem u').A.T) (phiA δ M (D.mem u).A.T (D.mem u').A.T) e
        (fun w => local_norm_nonneg_alt hcnt.1.le _ _ _) hKe hc' hde
        (fun J _ w hw => (hG2 u u' hmd ϖ hϖ Dsup hD0 hDb J w hw).2) (fun J _ w hw => hdom R J w hw))
  · have := summ_abstract (fun v => (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp) (fun _ => hsInner) n c c0
      (fun v h => Vm.V (localBesselDatumAtRealPlace (Y u u') hT hT' v) (f v) (locBlocks D (rhoReal D) v h.1)) cW hA1 ρ (hsum ρ)
    rw [hn] at this
    exact this
  · have := form_abstract (fun v => (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp) (fun _ => hsInner) n c c0
      (fun v h => Vm.V (localBesselDatumAtRealPlace (Y u u') hT hT' v) (f v) (locBlocks D (rhoReal D) v h.1)) cW hcW hA1
    rw [hn] at this
    exact hform.trans (le_of_eq this)
end Formalism.MainNotions.BridgeLemma
