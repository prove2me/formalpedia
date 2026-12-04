-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FibGr.basis_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:49.914497+00:00
-- url     : https://prove2.me/submissions/20c8a615-a571-4380-b79f-7d7949b3d694

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
import Definitions.hex_44.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfLift
import Theorems.hex_eb.hex_e1.Thm_GlobalTheory_CompanionTheory_FibGr_rp_class
import Theorems.hex_38.hex_84.Thm_GlobalTheory_CompanionTheory_FibGr_isLift_res
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_CompanionTheory_FibGr_rp_sum
import Theorems.hex_a2.hex_79.Thm_GlobalTheory_CompanionTheory_FibGr_rp_coef
import Theorems.hex_a2.hex_10.Thm_GlobalTheory_CompanionTheory_FibGr_rp_fAct
import Theorems.hex_dd.hex_bb.Thm_GlobalTheory_CompanionTheory_FibGr_exists_rp
import Theorems.hex_74.hex_10.Thm_GlobalTheory_CompanionTheory_FibGr_lft_spec
import Theorems.hex_41.hex_02.Thm_GlobalTheory_CompanionTheory_FibGr_rp_res
import Theorems.hex_7b.hex_bd.Thm_GlobalTheory_CompanionTheory_GrCech_res_res
import Theorems.hex_2b.hex_d1.Thm_GlobalTheory_CompanionTheory_GrForm_a_eq
import Theorems.hex_8d.hex_aa.Thm_GlobalTheory_CompanionTheory_GrForm_form_eq
import Theorems.hex_fe.hex_3e.Thm_GlobalTheory_CompanionTheory_GrForm_form_sub_mem
import Theorems.hex_b7.hex_80.Thm_GlobalTheory_CompanionTheory_GrForm_lft_spec
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_CompanionTheory_GrForm_rep_add
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_CompanionTheory_GrForm_rep_congr
import Theorems.hex_72.hex_7f.Thm_GlobalTheory_CompanionTheory_GrForm_rep_neg
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_CompanionTheory_GrForm_sum_wz_sub
import Theorems.hex_f9.hex_e3.Thm_GlobalTheory_CompanionTheory_GrForm_wz_mem
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FibGr
open GlobalTheory.CompanionTheory.GrForm (wz wz_mem rep_add rep_neg sum_wz_sub rep_congr a_eq form_eq form_sub_mem)
open GlobalTheory.CompanionTheory.GrCech (mulMor mulT_congr mulMor_add mulMor_mul mulMor_smul res_res pull_mk)
variable {b : Base} {L : b.Fun} {Y : Scheme.{0}} {qY : Y ⟶ Spec (CommRingCat.of b.R)} (𝔭 : Pts L qY)
namespace GlobalTheory.CompanionTheory.FibGr
theorem _root_.solution {W₀ : Y.Opens} {d : ℕ} (t₀ : Fin d → Γ(Y, W₀)) (P₀ : ObjectProperty (Thick L))
    (hP₀ : ∀ T, P₀ T → InY 𝔭 W₀ T) (r : ℕ) :
    ∃ ω : Idx r d → HU (GF L r) P₀ r, ∀ (W : Y.Opens) (hle : W ≤ W₀) (Q : ObjectProperty (Thick L)) (hQ₀ : Q ≤ P₀)
      (hF : IsFil (sP Q) (sFil Q)) (hQW : ∀ T, Q T → InY 𝔭 W T)
      (_ : Free 𝔭 W Q r (fun k T => lft 𝔭 W₀ T (t₀ k))) (h : HU (GF L r) Q r),
      ∃! f : Idx r d → Γ(Y, W), h = ∑ k, fAct 𝔭 hF hQW r (f k) ((resU (GF L r) hQ₀).pull r (ω k)) := by
  classical
  let u : Fin d → ∀ T : Thick L, T.B := fun k T => lft 𝔭 W₀ T (t₀ k)
  have hu : IsLift 𝔭 W₀ t₀ u := fun k T h => lft_spec 𝔭 T h _
  choose ω hω using fun k : Idx r d => exists_rp 𝔭 W₀ t₀ u hu P₀ hP₀ r (Pi.single k 1)
  refine ⟨ω, ?_⟩
  intro W hle Q hQ₀ hF hQW hFree h
  have hu' : IsLift 𝔭 W (fun i => rs hle (t₀ i)) u := isLift_res 𝔭 hle hu fun _ => rfl
  have hrep : ∀ f : Idx r d → Γ(Y, W), Rp 𝔭 (W := W) Q u f
      (∑ k, fAct 𝔭 hF hQW r (f k) ((resU (GF L r) hQ₀).pull r (ω k))) := by
    intro f
    have s1 := rp_sum 𝔭 hu' hQW Finset.univ
      (fun k I => f k * rs hle ((Pi.single k 1 : Idx r d → Γ(Y, W₀)) I)) _
      (fun k _ => rp_fAct 𝔭 hF hQW hu' (f k) _ _
        (rp_res 𝔭 W₀ W hle t₀ u hu P₀ Q hQ₀ hP₀ hQW r _ _ (hω k)))
    have e : (∑ k, fun I => f k * rs hle ((Pi.single k 1 : Idx r d → Γ(Y, W₀)) I)) = f := by
      funext I
      rw [Finset.sum_apply, Finset.sum_eq_single I]
      · simp
      · intro b _ hb'
        simp [Pi.single_eq_of_ne (Ne.symm hb')]
      · simp
    rwa [e] at s1
  obtain ⟨x, hx⟩ := hFree.1 h
  refine ⟨x, rp_class 𝔭 hx (hrep x), fun y hy => ?_⟩
  have hy' : Rp 𝔭 (W := W) Q u y h := by
    rw [hy]
    exact hrep y
  exact rp_coef 𝔭 hu' hQW hFree hy' hx
end GlobalTheory.CompanionTheory.FibGr
