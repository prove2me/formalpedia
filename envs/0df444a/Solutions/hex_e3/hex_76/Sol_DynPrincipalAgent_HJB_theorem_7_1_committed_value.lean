-- Prove2me | solution 1 for DynPrincipalAgent.HJB.theorem_7_1_committed_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:08:10.591168+00:00
-- url     : https://prove2.me/submissions/148e8bf0-4570-4786-a83f-7a6531907bd5

import Theorems.hex_7b.hex_05.Thm_DynPrincipalAgent_HJB_theorem_7_1_monotone

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP
open DynPrincipalAgent.HJB

theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T)
    (hR : M.R θ t ≤ M.Lbar θ t) :
    sSup ((fun x : ℝ => sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)}) '' Icc (M.R θ t) (M.Lbar θ t)) =
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.R θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
  have hub : ∀ y ∈ (fun x : ℝ => sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)}) '' Icc (M.R θ t) (M.Lbar θ t),
      y ≤ sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.R θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
    rintro _ ⟨x, hx, rfl⟩
    exact theorem_7_1_monotone M θ hM S hIh t ht (M.R θ t) x hx.1 hx.2
  exact le_antisymm (csSup_le ⟨_, mem_image_of_mem _ ⟨le_rfl, hR⟩⟩ hub)
    (le_csSup ⟨_, hub⟩ (mem_image_of_mem _ ⟨le_rfl, hR⟩))

