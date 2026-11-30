-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.iterated_difference_operator_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:47.004518+00:00
-- url     : https://prove2.me/submissions/cfe57e3c-d576-40dd-8b19-a4223adc742b

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_68.hex_6d.Thm_Formalism_HermitianLatticeCounting_P_lOneNorm_single
import Theorems.hex_b9.hex_97.Thm_Formalism_HermitianLatticeCounting_P_lOneNorm_sum_le
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.P Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (V P Λ : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup P] (jh : P → V) (Dop : Λ → Module.End ℂ V)
    (wt : Λ → ℕ) (N1 : P → ℕ) (Gam : ℝ) (Rad : ℕ) (hGam : 0 ≤ Gam)
    (hN1 : ∀ x y, N1 (x + y) ≤ N1 x + N1 y) (hN10 : N1 0 = 0)
    (hstep : ∀ μ l, N1 μ + wt l ≤ Rad → ∃ a : P →₀ ℂ, Dop l (jh μ) = a.sum (fun ν c => c • jh (μ + ν)) ∧
      (a.sum fun _ c => ‖c‖) ≤ Gam ∧ ∀ ν ∈ a.support, N1 ν ≤ wt l) :
    ∀ (μ : P) (al : List Λ), N1 μ + (al.map wt).sum ≤ Rad →
      ∃ a : P →₀ ℂ, (al.map Dop).prod (jh μ) = a.sum (fun ν c => c • jh (μ + ν)) ∧
        (a.sum fun _ c => ‖c‖) ≤ Gam ^ al.length ∧ ∀ ν ∈ a.support, N1 ν ≤ (al.map wt).sum := by
  classical
  intro μ al
  induction al with
  | nil =>
    intro _
    refine ⟨Finsupp.single 0 1, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro ν hν
      have : ν = 0 := by simpa using Finsupp.support_single_subset hν
      subst this
      simp [hN10]
  | cons l al ih =>
    intro hq
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons] at hq ⊢
    obtain ⟨a, ha1, ha2, ha3⟩ := ih (by omega)
    have hb : ∀ ν, ∃ b : P →₀ ℂ, ν ∈ a.support →
        (Dop l (jh (μ + ν)) = b.sum (fun ν' c => c • jh (μ + ν + ν')) ∧
        (b.sum fun _ c => ‖c‖) ≤ Gam ∧ ∀ ν' ∈ b.support, N1 ν' ≤ wt l) := by
      intro ν
      by_cases hν : ν ∈ a.support
      · have h1 := ha3 ν hν
        have h2 := hN1 μ ν
        obtain ⟨b, hb⟩ := hstep (μ + ν) l (by omega)
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => absurd h hν⟩
    choose b hb using hb
    let a' : P →₀ ℂ := ∑ ν ∈ a.support, ∑ ν' ∈ (b ν).support, Finsupp.single (ν + ν') (a ν * b ν ν')
    refine ⟨a', ?_, ?_, ?_⟩
    · rw [Module.End.mul_apply, ha1]
      have hΨ : a'.sum (fun ν c => c • jh (μ + ν)) =
          Finsupp.linearCombination ℂ (fun ν => jh (μ + ν)) a' :=
        (Finsupp.linearCombination_apply ℂ a').symm
      rw [hΨ]
      simp only [a', map_sum, Finsupp.linearCombination_single]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun ν hν => ?_
      rw [map_smul, (hb ν hν).1, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν' _ => ?_
      rw [mul_smul, add_assoc]
    · have h1 : lOneNorm a' ≤ ∑ ν ∈ a.support, ∑ ν' ∈ (b ν).support, ‖a ν‖ * ‖b ν ν'‖ := by
        refine (lOneNorm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
        refine (lOneNorm_sum_le _ _).trans (Finset.sum_le_sum fun ν' _ => ?_)
        rw [lOneNorm_single, norm_mul]
      calc (a'.sum fun _ c => ‖c‖) ≤ ∑ ν ∈ a.support, ∑ ν' ∈ (b ν).support, ‖a ν‖ * ‖b ν ν'‖ := h1
        _ ≤ ∑ ν ∈ a.support, ‖a ν‖ * Gam := by
            refine Finset.sum_le_sum fun ν hν => ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hb ν hν).2.1 (norm_nonneg _)
        _ = (a.sum fun _ c => ‖c‖) * Gam := by rw [Finsupp.sum, Finset.sum_mul]
        _ ≤ Gam ^ al.length * Gam := by gcongr
        _ = Gam ^ (al.length + 1) := by rw [pow_succ]
    · intro ν'' h
      have h1 := Finsupp.support_finsetSum h
      rw [Finset.mem_biUnion] at h1
      obtain ⟨ν, hν, h2⟩ := h1
      have h3 := Finsupp.support_finsetSum h2
      rw [Finset.mem_biUnion] at h3
      obtain ⟨ν', hν', h4⟩ := h3
      have h5 : ν'' = ν + ν' := by simpa using Finsupp.support_single_subset h4
      subst h5
      have e1 := hN1 ν ν'
      have e3 := ha3 ν hν
      have e4 := (hb ν hν).2.2 ν' hν'
      omega
end Formalism.MainNotions.BesselShellMomentBounds
