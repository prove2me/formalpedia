-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.lemma_one_three_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:13:33.493951+00:00
-- url     : https://prove2.me/submissions/93af7fb9-cc78-4096-99fb-1d874987d3fc

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Theorems.hex_77.hex_d3.Thm_Formalism_MainNotions_UnusedSlot33_tau_one_mem_orbit_set
import Theorems.hex_71.hex_47.Thm_Formalism_MainNotions_UnusedSlot33_even_addOrderOf_of_h_ne_zero
import Theorems.hex_74.hex_fc.Thm_Formalism_MainNotions_UnusedSlot33_cc_mem_zpowers_gOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6c.hex_50.Thm_Formalism_FrobeniusOrbits_hostOrbitCount
import Theorems.hex_29.hex_c7.Thm_Formalism_FrobeniusOrbits_hostOrbitsPlaces
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_a7.hex_0f.Thm_Formalism_HC_Frame_cc_mul_cc
import Theorems.hex_16.hex_60.Thm_Formalism_HC_Frame_hostOrbitCount
import Theorems.hex_62.hex_20.Thm_Formalism_HC_Frame_hostOrbitsPlaces
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_05.hex_57.Thm_Formalism_HC_Frame_iotaInv_mul
import Theorems.hex_a0.hex_5f.Thm_Formalism_HC_Frame_iotaInv_pow
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_22.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_cc_mul_cc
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) (hI : InertPart D) : PointsLemma D := by
  intro φ₀ hφ₀ h
  have hg1 : (gOf D φ₀ h).1 = φ₀ := rfl
  have hsg : sgc0 = ((1 : ℤˣ), (-1 : ℤˣ)) := by
    ext <;> simp [sgc0, c0]
  have hg : (gOf D φ₀ h).1 = c0 ∨ (gOf D φ₀ h).1 = ((1 : ℤˣ), (-1 : ℤˣ)) := by
    rw [hg1, ← hsg]
    exact hφ₀
  have hchg : D.R.chD (gOf D φ₀ h) = -1 := by
    change φ₀.2 = -1
    rcases hφ₀ with rfl | rfl
    · rfl
    · rw [hsg]
  have hcc : D.R.chD D.R.cc = -1 := rfl
  refine ⟨?_, ?_, ?_, ?_, cc_mem_zpowers_gOf D φ₀ h, hI φ₀ hφ₀ h, ?_⟩
  · intro τ hτ i
    have hτ' : D.R.chD τ = 1 := hτ
    constructor
    · intro he
      show D.R.chD _ = 1
      rw [map_mul, map_pow, hchg, hτ', he.neg_one_pow, one_mul]
    · intro ho
      refine ⟨D.R.cc * ((gOf D φ₀ h) ^ i * τ), ?_, ?_⟩
      · show D.R.chD _ = 1
        rw [map_mul, map_mul, map_pow, hchg, hτ', ho.neg_one_pow, hcc]
        decide
      · rw [← mul_assoc, cc_mul_cc, one_mul]
  · intro t i
    have := (Formalism.HC.Frame.hostOrbitsPlaces (φ := D.R.toFrame) _ hg (D.R.tau1 t) (tau_one_mem_orbit_set D.R.toFrame t) i).1
    show D.R.iotaInv (Formalism.HC.Frame.placeOf _).2 = _
    rw [this, Formalism.HC.Frame.iotaInv_mul, Formalism.HC.Frame.iotaInv_pow]
    change i • D.R.iotaInv (D.R.iota h) + D.R.iotaInv (D.R.iota t) = t + i • h
    rw [Formalism.HC.Frame.iotaInv_iota, Formalism.HC.Frame.iotaInv_iota, add_comm]
  · intro hc t i
    have := (Formalism.HC.Frame.hostOrbitsPlaces (φ := D.R.toFrame) _ hg (D.R.tau1 t) (tau_one_mem_orbit_set D.R.toFrame t) i).2.1
      (by rw [hg1]; exact hc)
    rw [this]
    rfl
  · intro hs t i
    have := (Formalism.HC.Frame.hostOrbitsPlaces (φ := D.R.toFrame) _ hg (D.R.tau1 t) (tau_one_mem_orbit_set D.R.toFrame t) i).2.2
      (by rw [hg1, hs, hsg])
    rw [this]
    exact mul_one _
  · intro hc τ hτ
    refine ⟨?_, even_addOrderOf_of_h_ne_zero D⟩
    rw [Formalism.HC.Frame.hostOrbitCount (φ := D.R.toFrame) _ (by rw [hg1]; exact hc) τ hτ]
    exact orderOf_ofAdd_eq_addOrderOf h
end Formalism.MainNotions.UnusedSlot33
