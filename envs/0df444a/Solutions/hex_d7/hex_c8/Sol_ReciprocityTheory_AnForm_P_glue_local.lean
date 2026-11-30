-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.glue_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:38:47.210924+00:00
-- url     : https://prove2.me/submissions/5056ef64-cb0e-4630-a2ad-b606fbbc7eba

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Theorems.hex_63.hex_a7.Thm_ReciprocityTheory_AnForm_P_chartBall_isOpen
import Theorems.hex_0c.hex_36.Thm_ReciprocityTheory_AnForm_P_chartBall_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution [T2Space X] (B : FinHolAtlas e X)
    (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) (f η : Fin B.n → X → ℝ)
    (δ Mb : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη0 : ∀ j, ∀ y ∈ chartBall B j 1, η j y = 0) (hη1 : ∀ j, ∀ y ∉ chartBall B j (9 / 8), η j y = -1)
    (hMb : ∀ j, ∀ y ∈ chartBall B j (5 / 4), |f j y| ≤ Mb)
    (hov : ∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f j y - f k y| ≤ δ)
    (y₀ : X) (k₀ : Fin B.n) (hk₀ : y₀ ∈ chartBall B k₀ 1) :
    ∃ W : Set X, IsOpen W ∧ y₀ ∈ W ∧ W ⊆ chartBall B k₀ 1 ∧
      (∀ j, y₀ ∈ chartBall B j (5 / 4) → W ⊆ chartBall B j (5 / 4)) ∧
      ∀ j, y₀ ∉ chartBall B j (5 / 4) → ∀ y ∈ W,
        glueArg B f η δ Mb j y + δ ≤ glueArg B f η δ Mb k₀ y := by
  classical
  have hcl : ∀ j, IsClosed ((B.chart j).symm '' closedBall (0 : Fin e → ℂ) (9 / 8)) := fun j =>
    ((isCompact_closedBall _ _).image_of_continuousOn ((B.chart j).continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans (h2 j)))).isClosed
  have hsub : ∀ j, chartBall B j (9 / 8) ⊆ (B.chart j).symm '' closedBall (0 : Fin e → ℂ) (9 / 8) := by
    intro j y hy
    exact ⟨B.chart j y, ball_subset_closedBall hy.2, (B.chart j).left_inv hy.1⟩
  have hnot : ∀ j, y₀ ∉ chartBall B j (5 / 4) →
      y₀ ∉ (B.chart j).symm '' closedBall (0 : Fin e → ℂ) (9 / 8) := by
    rintro j hj ⟨z, hz, rfl⟩
    have hzt : z ∈ (B.chart j).target := (closedBall_subset_closedBall (by norm_num)).trans (h2 j) hz
    apply hj
    refine ⟨(B.chart j).map_target hzt, ?_⟩
    show B.chart j ((B.chart j).symm z) ∈ ball (0 : Fin e → ℂ) (5 / 4)
    rw [(B.chart j).right_inv hzt]
    exact closedBall_subset_ball (by norm_num) hz
  obtain ⟨T, hT⟩ : ∃ T : Fin B.n → Set X, ∀ j, T j = if y₀ ∈ chartBall B j (5 / 4) then
      chartBall B j (5 / 4) else ((B.chart j).symm '' closedBall (0 : Fin e → ℂ) (9 / 8))ᶜ :=
    ⟨_, fun _ => rfl⟩
  refine ⟨chartBall B k₀ 1 ∩ ⋂ j, T j, ?_, ?_, Set.inter_subset_left, ?_, ?_⟩
  · refine (chartBall_isOpen B k₀ 1).inter (isOpen_iInter_of_finite fun j => ?_)
    rw [hT j]
    split_ifs
    · exact chartBall_isOpen B j _
    · exact (hcl j).isOpen_compl
  · refine ⟨hk₀, Set.mem_iInter.mpr fun j => ?_⟩
    rw [hT j]
    split_ifs with h
    · exact h
    · exact hnot j h
  · intro j hj y hy
    have hyj := Set.mem_iInter.mp hy.2 j
    rw [hT j, if_pos hj] at hyj
    exact hyj
  · intro j hj y hy
    have hyj := Set.mem_iInter.mp hy.2 j
    rw [hT j, if_neg hj] at hyj
    have hyk : y ∈ chartBall B k₀ (5 / 4) := chartBall_mono B k₀ (by norm_num) hy.1
    have hk : glueArg B f η δ Mb k₀ y = f k₀ y := by
      unfold glueArg
      rw [if_pos hyk, hη0 k₀ y hy.1, mul_zero, add_zero]
    rw [hk]
    unfold glueArg
    split_ifs with hy5
    · have hηj : η j y = -1 := hη1 j y (fun h => hyj (hsub j h))
      rw [hηj]
      have hd := (abs_le.mp (hov j k₀ y ⟨hy5, hyk⟩)).2
      nlinarith
    · have hm := (abs_le.mp (hMb k₀ y hyk)).1
      linarith
end ReciprocityTheory.AnForm.P
