-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.locInvOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:27:20.578072+00:00
-- url     : https://prove2.me/submissions/76535233-42f1-4d6e-864b-24e0ee5abd87

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensV
import Theorems.hex_b5.hex_be.Thm_Formalism_MainNotions_S_Gauge_continuous_expC
import Theorems.hex_3a.hex_fc.Thm_Formalism_MainNotions_S_Gauge_expC_injOn
import Theorems.hex_01.hex_78.Thm_Formalism_MainNotions_S_Gauge_lamM_apply
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9b.hex_39.Thm_Formalism_MainNotions_S_Gauge_uMat_expC
import Theorems.hex_db.hex_79.Thm_Formalism_MainNotions_S_Gauge_uMat_inj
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
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) : LocInvOf ε := by
  intro hT hJ
  obtain ⟨s₁, hs₁, hTs⟩ := hT
  obtain ⟨ρ₀, hρ₀, hinj⟩ := expC_injOn ε
  refine ⟨min s₁ ρ₀, lt_min hs₁ hρ₀, fun s hs hss z A hA hAs hzA => ?_⟩
  have hinjs : Set.InjOn (expC ε) (Metric.ball 0 s) :=
    hinj.mono (Metric.ball_subset_ball (hss.trans (min_le_right _ _)))
  obtain ⟨U, hU, φ, hφ, hΘ, hsub⟩ := hTs s hs (hss.trans (min_le_left _ _)) z
  have hexp : ∀ t ∈ U, expC ε (φ t) = z * expC ε t := by
    intro t ht
    apply uMat_inj
    show _ = uMat z * uMat (expC ε t)
    simp only [uMat_expC]
    exact hΘ t ht
  set T := expC ε ⁻¹' A ∩ Metric.ball 0 s with hTdef
  have hTU : ∀ t ∈ T, t ∈ U ∧ φ t ∈ Metric.ball (0 : EL ε) s := fun t ht =>
    hsub t ht.2 (hzA ⟨expC ε t, ht.1, rfl⟩)
  have himage : φ '' T = expC ε ⁻¹' ((fun g => z * g) '' A) ∩ Metric.ball 0 s := by
    ext t'
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, (hTU t ht).2⟩
      show expC ε (φ t) ∈ (fun g => z * g) '' A
      rw [hexp t (hTU t ht).1]
      exact ⟨expC ε t, ht.1, rfl⟩
    · rintro ⟨⟨a, ha, hza⟩, ht'⟩
      obtain ⟨t, htb, rfl⟩ := hAs ha
      have htT : t ∈ T := ⟨ha, htb⟩
      refine ⟨t, htT, hinjs (hTU t htT).2 ht' ?_⟩
      rw [hexp t (hTU t htT).1]
      exact hza
  have hinjT : Set.InjOn φ T := by
    intro a ha b hb e
    apply hinjs ha.2 hb.2
    have e2 := congrArg (expC ε) e
    rw [hexp a (hTU a ha).1, hexp b (hTU b hb).1] at e2
    exact mul_left_cancel e2
  have hzAm : MeasurableSet ((fun g => z * g) '' A) := by
    have : (fun g => z * g) '' A = (fun g => z⁻¹ * g) ⁻¹' A := by
      ext g
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
      · intro hg
        exact ⟨z⁻¹ * g, hg, by simp⟩
    rw [this]
    exact (continuous_const_mul z⁻¹).measurable hA
  have hTm : MeasurableSet T := ((continuous_expC ε).measurable hA).inter measurableSet_ball
  rw [lamM_apply ε s hzAm, lamM_apply ε s hA, ← himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hTm
      (fun t ht => ((hφ.differentiableAt (hU.mem_nhds (hTU t ht).1)).hasFDerivAt).hasFDerivWithinAt) hinjT]
  refine setLIntegral_congr_fun hTm (fun t ht => ?_)
  simp only [jd]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, hJ U φ (uMat z) hU hφ hΘ t (hTU t ht).1]
end Formalism.MainNotions.S.Gauge
