-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.BetaLUniq.GN.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:23:38.698819+00:00
-- url     : https://prove2.me/submissions/5b11fb7c-acea-4e1f-9534-b037e39f5f7e

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Theorems.hex_13.hex_11.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_last_eq
import Theorems.hex_4e.hex_ac.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_vec_zero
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [StarRing E]
namespace PI.UnitaryGroupMassFormula.BetaLUniq.GN
theorem _root_.solution {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (c c' : Fin (r + 1) → E)
    (h1 : Z *ᵥ c' = Pi.single (Fin.last r) (T * c (Fin.last r)))
    (h2 : Zᴴ *ᵥ c = Pi.single (Fin.last r) (T' * c' (Fin.last r)))
    (hG : det Z * star (det Z) - T * T' * (det (Z.submatrix Fin.castSucc Fin.castSucc) *
      star (det (Z.submatrix Fin.castSucc Fin.castSucc))) ≠ 0) : c = 0 ∧ c' = 0 := by
  set d := det (Z.submatrix Fin.castSucc Fin.castSucc) with hd
  have e1 := last_eq Z c' _ h1
  have hsub : det (Zᴴ.submatrix Fin.castSucc Fin.castSucc) = star d := by
    rw [hd, ← det_conjTranspose, conjTranspose_submatrix]
  have e2 := last_eq Zᴴ c _ h2
  rw [det_conjTranspose, hsub] at e2
  have hcl : c (Fin.last r) = 0 := by
    have h5 : (det Z * star (det Z) - T * T' * (d * star d)) * c (Fin.last r) = 0 := by
      linear_combination (det Z) * e2 + (star d * T') * e1
    exact (mul_eq_zero.mp h5).resolve_left hG
  have hcl' : c' (Fin.last r) = 0 := by
    have h5 : (det Z * star (det Z) - T * T' * (d * star d)) * c' (Fin.last r) = 0 := by
      linear_combination (star (det Z)) * e1 + (d * T) * e2
    exact (mul_eq_zero.mp h5).resolve_left hG
  have hnd : det Z ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hG
    rw [hc.1, hc.2]
    simp
  refine ⟨?_, ?_⟩
  · refine vec_zero Zᴴ c ?_ hcl ?_
    · rw [h2, hcl', mul_zero, Pi.single_zero]
    · rw [det_conjTranspose, hsub]
      rcases hnd with h6 | h6
      · exact Or.inl (star_ne_zero.mpr h6)
      · exact Or.inr (star_ne_zero.mpr h6)
  · exact vec_zero Z c' (by rw [h1, hcl, mul_zero, Pi.single_zero]) hcl' hnd
end PI.UnitaryGroupMassFormula.BetaLUniq.GN
