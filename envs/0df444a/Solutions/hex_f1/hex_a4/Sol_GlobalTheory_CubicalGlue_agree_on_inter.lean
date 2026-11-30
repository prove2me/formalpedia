-- Prove2me | solution 1 for GlobalTheory.CubicalGlue.agree_on_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:26:32.466804+00:00
-- url     : https://prove2.me/submissions/cd199f25-6f1a-42c1-abb1-f16ff18fbd49

import Mathlib
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobal
import Theorems.hex_ef.hex_9d.Thm_GlobalTheory_CubicalGlue_cov_mono
import Theorems.hex_b9.hex_10.Thm_GlobalTheory_CubicalGlue_isMetric_mono
import Theorems.hex_fd.hex_65.Thm_GlobalTheory_T_metric_determined_by_curvature_zero_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CubicalGlue
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.CubicalGlue
theorem _root_.solution [FiniteDimensional ℂ E] {B U U' : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) {j : Fl g → Pt E g → ℂ}
    {r : E → ℂ} {h h' : Pt E g → ℝ} (hU : IsOpen U) (hUB : U ⊆ B) (hU' : IsOpen U')
    (hh : IsCubicalMetric U τ j r h) (hh' : IsCubicalMetric U' τ j r h') :
    Set.EqOn h h' (cov (U ∩ U') g) := by
  have hp : IsPeriodMap (U ∩ U') τ :=
    ⟨hU.inter hU', fun i k => (hτ.2.1 i k).mono (Set.inter_subset_left.trans hUB),
      fun b hb => hτ.2.2 b (hUB hb.1)⟩
  refine GlobalTheory.T.metric_determined_by_curvature_zero_section hp j h h' (isMetric_mono hh.1 Set.inter_subset_left)
    (isMetric_mono hh'.1 Set.inter_subset_right) ?_ ?_
  · intro P hP v w
    have e1 := hh.2.1 P (cov_mono Set.inter_subset_left hP) v w
    have e2 := hh'.2.1 P (cov_mono Set.inter_subset_right hP) v w
    linarith
  · intro b hb
    have e1 := hh.2.2 b hb.1
    have e2 := hh'.2.2 b hb.2
    have hne : ‖r b‖ ^ 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e1
      exact zero_ne_one e1
    exact mul_right_cancel₀ hne (e1.trans e2.symm)
end GlobalTheory.CubicalGlue
