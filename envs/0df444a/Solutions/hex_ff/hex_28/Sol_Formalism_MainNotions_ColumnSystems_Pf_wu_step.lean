-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wu_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:14.930678+00:00
-- url     : https://prove2.me/submissions/05aecc6f-f276-465e-8e9a-4d34c5c2d907

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Theorems.hex_dc.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_wu_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {r : ℕ} (lam : Fin r → ℤ) (hlam : Antitone lam) (a : ℕ) (ha : a < 2 * r + 1) :
    if decide (a < r ∨ a = 2 * r) = true then Strip (wuSt lam (a + 1)) (wuSt lam a) (wuDeg lam a)
      else Strip (wuSt lam a) (wuSt lam (a + 1)) (wuDeg lam a) := by
  have hadj : ∀ i j : Fin r, i.val + 1 = j.val → lam j ≤ lam i := fun i j hij =>
    hlam (Fin.le_def.mpr (by omega))
  rcases lt_or_ge a r with h1 | h1
  · rw [if_pos (by rw [decide_eq_true_eq]; omega)]
    refine ⟨fun l => ?_, fun i j hij => ?_, ?_⟩
    · unfold wuSt
      have := l.2
      split_ifs <;> omega
    · unfold wuSt
      have := hadj i j hij
      have := i.2
      have := j.2
      split_ifs <;> omega
    · have e : wuDeg lam a = (lam ⟨a, h1⟩).toNat := by
        unfold wuDeg wuLam
        rw [if_pos h1, dif_pos h1]
      rw [e]
      apply wu_sum _ _ ⟨a, h1⟩
      · unfold wuSt
        dsimp only
        split_ifs <;> omega
      · intro l hl
        have hl' : l.val ≠ a := fun h => hl (Fin.ext h)
        unfold wuSt
        split_ifs <;> omega
  · rcases lt_or_ge a (2 * r) with h2 | h2
    · rw [if_neg (by rw [decide_eq_true_eq]; omega)]
      have h3 : 2 * r - 1 - a < r := by omega
      refine ⟨fun l => ?_, fun i j hij => ?_, ?_⟩
      · unfold wuSt
        have := l.2
        split_ifs <;> omega
      · unfold wuSt
        have := hadj i j hij
        have := i.2
        have := j.2
        split_ifs <;> omega
      · have e : wuDeg lam a = (-(lam ⟨2 * r - 1 - a, h3⟩)).toNat := by
          unfold wuDeg wuLam
          rw [if_neg (by omega), if_pos h2, dif_pos h3]
        rw [e]
        apply wu_sum _ _ ⟨2 * r - 1 - a, h3⟩
        · unfold wuSt
          dsimp only
          split_ifs <;> omega
        · intro l hl
          have hl' : l.val ≠ 2 * r - 1 - a := fun h => hl (Fin.ext h)
          have := l.2
          unfold wuSt
          split_ifs <;> omega
    · have h4 : a = 2 * r := by omega
      rw [if_pos (by rw [decide_eq_true_eq]; omega)]
      have e : wuDeg lam a = 0 := by
        unfold wuDeg
        rw [if_neg (by omega), if_neg (by omega)]
      rw [e]
      refine ⟨fun l => ?_, fun i j hij => ?_, ?_⟩
      · unfold wuSt
        have := l.2
        split_ifs <;> omega
      · unfold wuSt
        have := hadj i j hij
        have := i.2
        have := j.2
        split_ifs <;> omega
      · have : wuSt lam (a + 1) = wuSt lam a := by
          funext l
          have := l.2
          unfold wuSt
          split_ifs <;> omega
        rw [this]
        simp
end Formalism.MainNotions.ColumnSystems.Pf
