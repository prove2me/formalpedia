-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.isCompact_lg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:13:56.989794+00:00
-- url     : https://prove2.me/submissions/7548a350-8ee4-45a8-b0de-924f966f2056

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Theorems.hex_26.hex_ce.Thm_GlobalTheory_CompanionTheory_SobGL_lgArg_continuous
import Theorems.hex_ca.hex_96.Thm_GlobalTheory_CompanionTheory_SobGL_one_le_lgArg
import Theorems.hex_cf.hex_8d.Thm_GlobalTheory_CompanionTheory_SobGL_entry_sq_le_lgArg
import Theorems.hex_4c.hex_5a.Thm_GlobalTheory_CompanionTheory_SobGL_lg_eq_log_lgArg
import Theorems.hex_5a.hex_82.Thm_GlobalTheory_CompanionTheory_SobGL_pairOf_isInducing
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_CompanionTheory_SobGL_isCompact_entryBox
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL
namespace GlobalTheory.CompanionTheory.SobGL
theorem _root_.solution {n : ℕ} (R : ℝ) : IsCompact {y : G n | lg y.val ≤ R} := by
  rw [pairOf_isInducing.isCompact_iff]
  have hset : pairOf '' {y : G n | lg y.val ≤ R} =
      {p : Mat n × Mat n | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 ∧ lgArg p ≤ Real.exp R} := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨by simp [pairOf], by simp [pairOf], ?_⟩
      have hinv : (y⁻¹ : G n).val = y.val⁻¹ := Matrix.coe_units_inv y
      have hy' : Real.log (lgArg (pairOf y)) ≤ R := by
        have : lg y.val = Real.log (lgArg (pairOf y)) := by
          rw [lg_eq_log_lgArg, pairOf, hinv]
        rw [← this]; exact hy
      have hpos : 0 < lgArg (pairOf y) := lt_of_lt_of_le one_pos (one_le_lgArg _)
      exact (Real.log_le_iff_le_exp hpos).1 hy'
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨p.1, p.2, h1, h2⟩, ?_, ?_⟩
      · set y : G n := ⟨p.1, p.2, h1, h2⟩ with hy
        have hinv : (y⁻¹ : G n).val = y.val⁻¹ := Matrix.coe_units_inv y
        have hpy : pairOf y = p := rfl
        have : lg y.val = Real.log (lgArg p) := by
          rw [lg_eq_log_lgArg, ← hinv, ← hpy]; rfl
        have hpos : 0 < lgArg p := lt_of_lt_of_le one_pos (one_le_lgArg _)
        show lg y.val ≤ R
        rw [this]
        exact (Real.log_le_iff_le_exp hpos).2 h3
      · rfl
  rw [hset]
  have hbox : IsCompact ({m : Mat n | ∀ a b, ‖m a b‖ ≤ Real.sqrt (Real.exp R)} ×ˢ
      {m : Mat n | ∀ a b, ‖m a b‖ ≤ Real.sqrt (Real.exp R)}) :=
    (isCompact_entryBox _).prod (isCompact_entryBox _)
  refine hbox.of_isClosed_subset ?_ ?_
  · have c1 : IsClosed {p : Mat n × Mat n | p.1 * p.2 = 1} :=
      isClosed_eq (continuous_fst.matrix_mul continuous_snd) continuous_const
    have c2 : IsClosed {p : Mat n × Mat n | p.2 * p.1 = 1} :=
      isClosed_eq (continuous_snd.matrix_mul continuous_fst) continuous_const
    have c3 : IsClosed {p : Mat n × Mat n | lgArg p ≤ Real.exp R} :=
      isClosed_le lgArg_continuous continuous_const
    exact c1.inter (c2.inter c3)
  · rintro p ⟨-, -, h3⟩
    have hb : ∀ a b, ‖p.1 a b‖ ^ 2 + ‖p.2 a b‖ ^ 2 ≤ Real.exp R := fun a b =>
      (entry_sq_le_lgArg p a b).trans h3
    refine ⟨fun a b => Real.le_sqrt_of_sq_le ?_, fun a b => Real.le_sqrt_of_sq_le ?_⟩
    · have := hb a b; nlinarith [sq_nonneg ‖p.2 a b‖]
    · have := hb a b; nlinarith [sq_nonneg ‖p.1 a b‖]
end GlobalTheory.CompanionTheory.SobGL
