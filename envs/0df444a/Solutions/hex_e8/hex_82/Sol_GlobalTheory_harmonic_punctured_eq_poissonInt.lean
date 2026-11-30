-- Prove2me | solution 1 for GlobalTheory.harmonic_punctured_eq_poissonInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:35.192684+00:00
-- url     : https://prove2.me/submissions/4c758a5a-5938-4d17-92ff-fb4f6a3f7ae9

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_4b.hex_73.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtA
import Definitions.hex_79.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDisc
import Theorems.hex_b5.hex_39.Thm_GlobalTheory_punct_le_zero_of_meanValue
import Theorems.hex_71.hex_18.Thm_ReciprocityTheory_AnForm_A_poissonInt_harmonicAt
import Theorems.hex_f9.hex_0b.Thm_ReciprocityTheory_AnForm_A_poissonInt_tendsto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
open GlobalTheory
open Real InnerProductSpace ReciprocityTheory.AnForm.A
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R : ℝ) (f : ℂ → ℝ), 0 < R → R ≤ 1 →
      InnerProductSpace.HarmonicOnNhd f (Metric.closedBall 0 R \ {0}) →
      (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, z ≠ 0 →
        |f z| ≤ K - ε * Real.log ‖z‖) →
      ∀ w ∈ Metric.ball (0 : ℂ) R, w ≠ 0 → f w = ReciprocityTheory.AnForm.A.poissonInt f R w := by
  classical
  intro R f hR _ hf hgrow w hw hw0
  have hsph : sphere (0 : ℂ) R ⊆ closedBall 0 R \ {0} := fun x hx =>
    ⟨sphere_subset_closedBall hx, by
      intro h0
      rw [Set.mem_singleton_iff] at h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hx
      exact hR.ne hx⟩
  have hfc : ContinuousOn f (closedBall 0 R \ {0}) := hf.continuousOn
  have hgs : ContinuousOn f (sphere 0 R) := hfc.mono hsph
  set Φ : ℂ → ℝ := fun v ↦ if v ∈ ball (0 : ℂ) R then poissonInt f R v else f v with hΦ
  have hΦb : ∀ v ∈ ball (0 : ℂ) R, Φ v = poissonInt f R v := fun v hv ↦ by
    rw [hΦ]; exact if_pos hv
  have hΦs : ∀ v ∈ sphere (0 : ℂ) R, Φ v = f v := fun v hv ↦ by
    have : v ∉ ball (0 : ℂ) R := by
      rw [mem_sphere_zero_iff_norm] at hv
      simp [hv]
    rw [hΦ]; exact if_neg this
  have hH : ∀ v ∈ ball (0 : ℂ) R, HarmonicAt Φ v := fun v hv ↦ by
    have he : Φ =ᶠ[𝓝 v] poissonInt f R := by
      filter_upwards [isOpen_ball.mem_nhds hv] with x hx using hΦb x hx
    rw [harmonicAt_congr_nhds he]
    exact poissonInt_harmonicAt hR hgs hv
  have hΦc : ContinuousOn Φ (closedBall 0 R) := by
    rw [← ball_union_sphere]
    intro x hx
    rcases hx with hx | hx
    · exact (hH x hx).1.continuousAt.continuousWithinAt
    · rw [continuousWithinAt_union]
      constructor
      · have ht := poissonInt_tendsto hR hgs hx
        rw [ContinuousWithinAt, hΦs x hx]
        exact ht.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ (hΦb v hv).symm)
      · exact (hgs x hx).congr (fun v hv ↦ hΦs v hv) (hΦs x hx)
  obtain ⟨B, hB⟩ : ∃ B, ∀ ζ ∈ closedBall (0 : ℂ) R, |Φ ζ| ≤ B := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hΦc
    exact ⟨M, fun ζ hζ ↦ by simpa [Real.norm_eq_abs] using hM ζ hζ⟩
  have hmv : ∀ a s, 0 < s → closedBall a s ⊆ ball (0 : ℂ) R \ {0} →
      CircleIntegrable f a s ∧ CircleIntegrable Φ a s ∧
      circleAverage f a s = f a ∧ circleAverage Φ a s = Φ a := by
    intro a s hs hsub
    have hsB : sphere a |s| ⊆ closedBall (0 : ℂ) R \ {0} := by
      rw [abs_of_pos hs]
      intro x hx
      have := hsub (sphere_subset_closedBall hx)
      exact ⟨ball_subset_closedBall this.1, this.2⟩
    refine ⟨(hfc.mono hsB).circleIntegrable', (hΦc.mono (hsB.trans Set.diff_subset)).circleIntegrable',
      ?_, ?_⟩
    · apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
      rw [abs_of_pos hs]
      intro x hx
      have := hsub hx
      exact hf x ⟨ball_subset_closedBall this.1, this.2⟩
    · apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
      rw [abs_of_pos hs]
      exact fun x hx ↦ hH x (hsub hx).1
  have hcu : ContinuousOn (fun z ↦ f z - Φ z) (closedBall 0 R \ {0}) :=
    hfc.sub (hΦc.mono Set.diff_subset)
  have h1 : f w - Φ w ≤ 0 := by
    refine punct_le_zero_of_meanValue (u := fun z ↦ f z - Φ z) hR hcu ?_ ?_ ?_ hw hw0
    · intro ζ hζ; simp [hΦs ζ hζ]
    · intro a s hs hsub
      obtain ⟨i1, i2, e1, e2⟩ := hmv a s hs hsub
      rw [circleAverage_fun_sub i1 i2, e1, e2]
    · intro ε hε
      obtain ⟨K, hK⟩ := hgrow ε hε
      refine ⟨K + B, fun z hz hz0 ↦ ?_⟩
      have a1 := hK z hz hz0
      have a2 := hB z hz
      have a3 := le_abs_self (f z)
      have a4 := neg_abs_le (Φ z)
      linarith
  have h2 : Φ w - f w ≤ 0 := by
    refine punct_le_zero_of_meanValue (u := fun z ↦ Φ z - f z) hR
      ((hΦc.mono Set.diff_subset).sub hfc) ?_ ?_ ?_ hw hw0
    · intro ζ hζ; simp [hΦs ζ hζ]
    · intro a s hs hsub
      obtain ⟨i1, i2, e1, e2⟩ := hmv a s hs hsub
      rw [circleAverage_fun_sub i2 i1, e1, e2]
    · intro ε hε
      obtain ⟨K, hK⟩ := hgrow ε hε
      refine ⟨K + B, fun z hz hz0 ↦ ?_⟩
      have a1 := hK z hz hz0
      have a2 := hB z hz
      have a3 := neg_abs_le (f z)
      have a4 := le_abs_self (Φ z)
      linarith
  rw [← hΦb w hw]
  linarith
end GlobalTheory
