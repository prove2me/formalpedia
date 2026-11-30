-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.log_X_lower_of_corollary_five_six
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:33.024369+00:00
-- url     : https://prove2.me/submissions/07c6968d-d1b2-4bd9-8bfd-99ec52fddcf6

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_c7.hex_7a.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataA_fam
import Theorems.hex_03.hex_40.Thm_Formalism_MainNotions_GlobalTheoryTheory_family_part_five_of_explicit_constants
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_f4.Thm_Formalism_MainNotions_ShortIntervalPrimes_log_height_family_of_data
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : StandardLattice.FamilyVandermondeCountExplicit Fm) : ShortIntervalPrimes.proportionalityInputFamily Fm := by
  have hB : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
      ∃ (Δ : ℝ) (w : ℕ → (Fm.D x i).what₂.Tau → ℝ),
        StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc (max 5 (Fm.CYL + 1)) Δ w :=
    ⟨(44 : ℝ) ^ 4, fun x h3 hx i => ⟨_, _, (JDB.dataA_fam Fm x h3 hx i).1⟩⟩
  refine ShortIntervalPrimes.log_height_family_of_data Fm (max 5 (Fm.CYL + 1)) (family_part_five_of_explicit_constants Fm h) hB ?_
  intro K
  refine ⟨max ((44 : ℝ) ^ 4) ((max K 44) ^ 4), fun x hxK hx1 i => ?_⟩
  have hK' : (0 : ℝ) ≤ max K 44 := le_trans (by norm_num) (le_max_right _ _)
  have S := Fm.sizes x hx1 i
  have hxx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hx : (max K 44) ^ 4 ≤ (Fm.L x i).sc.x := by rw [hxx]; exact le_trans (le_max_right _ _) hxK
  have hx1' : 1 ≤ (Fm.L x i).sc.x := (Fm.L x i).sc.one_lt_alt.le
  have hx0 : 0 < (Fm.L x i).sc.x := by linarith [(Fm.L x i).sc.one_lt_alt]
  have he := (Fm.L x i).sc.eps_pos
  have he2 := (Fm.L x i).sc.eps_lt
  have h1 := S.2.1
  simp only [SizeM, szTh] at h1
  have hkey : (Fm.L x i).sc.x ^ (-((Fm.L x i).sc.eps / 100)) *
      Real.sqrt ((Fm.L x i).sc.x * (Fm.L x i).sc.delta1)
      = (Fm.L x i).sc.x ^ (-((Fm.L x i).sc.eps / 100) + (1 + -((Fm.L x i).sc.eps / 8)) * (1 / 2)) := by
    simp only [Formalism.BasicNotions.Scale.delta1]
    rw [Real.sqrt_eq_rpow, show (Fm.L x i).sc.x * (Fm.L x i).sc.x ^ (-((Fm.L x i).sc.eps / 8)) =
      (Fm.L x i).sc.x ^ (1 + -((Fm.L x i).sc.eps / 8)) by
      rw [Real.rpow_add hx0, Real.rpow_one], ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
  have hge : (Fm.L x i).sc.x ^ ((1 : ℝ) / 4) ≤
      (Fm.L x i).sc.x ^ (-((Fm.L x i).sc.eps / 100) + (1 + -((Fm.L x i).sc.eps / 8)) * (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hK4 : max K 44 ≤ (Fm.L x i).sc.x ^ ((1 : ℝ) / 4) := by
    have h2 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (max K 44) ^ 4) hx
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK'] at h2
    norm_num at h2
    exact max_le h2.1 h2.2
  linarith [h1.1, le_max_left K 44]
end _root_.Formalism.MainNotions.ShortIntervalPrimes
end Formalism.MainNotions.GlobalTheoryTheory
