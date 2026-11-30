-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SkewWords.bound_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:45:27.380022+00:00
-- url     : https://prove2.me/submissions/df997904-ca0d-4bad-af99-e574b058645b

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
import Theorems.hex_59.hex_22.Thm_GlobalTheory_CompanionTheory_SkewWords_norm_le_bsum
import Theorems.hex_1e.hex_fb.Thm_GlobalTheory_CompanionTheory_SkewWords_bsum_nonneg
import Theorems.hex_cf.hex_4c.Thm_GlobalTheory_CompanionTheory_SkewWords_qsum_le_succ
import Theorems.hex_79.hex_f4.Thm_GlobalTheory_CompanionTheory_SkewWords_qsum_lap_le
import Theorems.hex_e8.hex_bc.Thm_GlobalTheory_CompanionTheory_SkewWords_lap_comm_bound
import Theorems.hex_29.hex_b0.Thm_GlobalTheory_CompanionTheory_SkewWords_core
import Theorems.hex_d9.hex_a1.Thm_GlobalTheory_CompanionTheory_SkewWords_bsum_le_of_sq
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
open Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewWords
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  (X : ι → Module.End ℂ V)
namespace GlobalTheory.CompanionTheory.SkewWords
theorem _root_.solution (hs : ∀ i u v, ⟪X i u, v⟫_ℂ = -⟪u, X i v⟫_ℂ) (c : ι → ι → ι → ℝ)
    (hc : ∀ i j, X i * X j - X j * X i = ∑ k, (c i j k : ℂ) • X k) (m : ℕ)
    (h0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, bsum X m u ≤ C * qsum X m u)
    (h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, bsum X (m + 1) u ≤ C * qsum X (m + 1) u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, bsum X (m + 2) u ≤ C * qsum X (m + 2) u := by
  obtain ⟨C₁, hC₁, k₁⟩ := h0
  obtain ⟨C₂, hC₂, k₂⟩ := h1
  obtain ⟨C₃, hC₃, k₃⟩ := lap_comm_bound X c hc (m + 1)
  set N : ℝ := ((Fintype.card (List.Vector ι (m + 2)) : ℕ) : ℝ) with hN
  refine ⟨N ^ 2 * (C₁ + C₃ * C₂), by positivity, fun u => ?_⟩
  set b := bsum X (m + 2) u with hb
  have hb0 : 0 ≤ b := bsum_nonneg X _ u
  set D := bsum X m (lap X u) + C₃ * bsum X (m + 1) u with hD
  have hD0 : 0 ≤ D := add_nonneg (bsum_nonneg X _ _) (mul_nonneg hC₃ (bsum_nonneg X _ _))
  have key : ∀ v : List.Vector ι (m + 2), ‖wd X v.1 u‖ ^ 2 ≤ b * D := by
    rintro ⟨w₀, hw₀⟩
    rcases w₀ with _ | ⟨i, _ | ⟨a, w⟩⟩
    · simp at hw₀
    · simp at hw₀
    have hw : w.length = m := by simpa using hw₀
    have t1 : ‖wd X (a :: a :: w) u‖ ≤ b := norm_le_bsum X _ (by simp [hw]) u
    have t2 : ‖wd X w (lap X u)‖ ≤ bsum X m (lap X u) := norm_le_bsum X _ hw _
    have t3 : ‖wd X (a :: w) u‖ ≤ bsum X (m + 1) u := norm_le_bsum X _ (by simp [hw]) u
    have t4 := k₃ (a :: w) (by simp [hw]) u
    have s1 := mul_le_mul t1 t2 (norm_nonneg _) hb0
    have s2 := mul_le_mul t3 t4 (norm_nonneg _) (bsum_nonneg X _ u)
    refine (core X hs i a w u).trans ((add_le_add s1 s2).trans (le_of_eq ?_))
    rw [hD]; ring
  have hbD : b ≤ N ^ 2 * D := bsum_le_of_sq X (m + 2) u D hD0 key
  have q1 : qsum X m (lap X u) ≤ qsum X (m + 2) u :=
    (qsum_lap_le X m u).trans (qsum_le_succ X _ u)
  have q2 : qsum X (m + 1) u ≤ qsum X (m + 2) u := qsum_le_succ X _ u
  have d1 : bsum X m (lap X u) ≤ C₁ * qsum X (m + 2) u :=
    (k₁ _).trans (mul_le_mul_of_nonneg_left q1 hC₁)
  have d2 : C₃ * bsum X (m + 1) u ≤ C₃ * (C₂ * qsum X (m + 2) u) :=
    mul_le_mul_of_nonneg_left ((k₂ _).trans (mul_le_mul_of_nonneg_left q2 hC₂)) hC₃
  have hDle : D ≤ (C₁ + C₃ * C₂) * qsum X (m + 2) u := by
    rw [hD]; nlinarith
  calc b ≤ N ^ 2 * D := hbD
    _ ≤ N ^ 2 * ((C₁ + C₃ * C₂) * qsum X (m + 2) u) := mul_le_mul_of_nonneg_left hDle (by positivity)
    _ = _ := by ring
end GlobalTheory.CompanionTheory.SkewWords
