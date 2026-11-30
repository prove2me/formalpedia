-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_height_hypotheses_89344881efc4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:26.40365+00:00
-- url     : https://prove2.me/submissions/31280192-166f-480b-ad61-3dfdff7ce4d7

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
theorem _root_.solution (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    let V := sampleSystem a ha₀ ha₁
    IsRatVec lamG ∧ ‖lamG‖ ≤ 1 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ V.ta0 1 ∧ IsRatNum ((1 / 4 : ℝ) ^ 2) ∧
      (∀ τ, (1 / 4 : ℝ) ≤ ncGap 1 lamG τ) ∧
      (∀ τ i, i + 1 < 2 → i + 1 ≠ 1 → (1 : ℝ) ≤ gapAtIndex lamG τ i) ∧ V.arithNef 2 lamG ((1 / 4) ^ 2) := by
  intro V
  have hg : ∀ τ, gap2 lamG τ = 1 / 4 := by
    intro τ
    simp [gap2, lamG]
  refine ⟨?_, ?_, by norm_num, ?_, ⟨1 / 16, by push_cast; norm_num⟩, ?_, ?_, ?_⟩
  · intro p
    simp only [lamG]
    split_ifs
    · exact ⟨1 / 4, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun p => ?_
    rw [Real.norm_eq_abs]
    simp only [lamG]
    split_ifs <;> norm_num
  · show (1 / 4 : ℝ) ≤ 1 / 2
    norm_num
  · intro τ
    rw [ncGap_two, hg]
  · intro τ i hi hij
    omega
  · show IsDominantWeight lamG
    rw [isDominant_two]
    intro τ
    rw [hg]
    norm_num
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
