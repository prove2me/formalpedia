-- Prove2me | solution 1 for FoundationsML.ModelSelection.convex_surrogate_bound_attained_hinge_square
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:07:07.712033+00:00
-- url     : https://prove2.me/submissions/28e53762-5732-4e78-99e1-9ba19d7c7e3c

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

theorem solution (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2) (fun _ => 0) -
        ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
          (BayesScore (fun _ : Unit => (1 - θ) / 2)) = θ ∧
    θ = 2 * (1 / 2) * (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
        (fun t => max 0 (1 + t)) (fun _ => 0) -
      ∫ x, 2 * min ((fun _ : Unit => (1 - θ) / 2) x) (1 - (fun _ : Unit => (1 - θ) / 2) x)
        ∂(Measure.dirac ())) ^ (1 / 1 : ℝ) ∧
    θ = 2 * (1 / 2) * (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
        (fun t => (1 + t) ^ 2) (fun _ => 0) -
      ∫ x, 4 * (fun _ : Unit => (1 - θ) / 2) x * (1 - (fun _ : Unit => (1 - θ) / 2) x)
        ∂(Measure.dirac ())) ^ (1 / 2 : ℝ) ∧
    θ = 2 * (1 / 2) * (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
        (fun t => (max 0 (1 + t)) ^ 2) (fun _ => 0) -
      ∫ x, 4 * (fun _ : Unit => (1 - θ) / 2) x * (1 - (fun _ : Unit => (1 - θ) / 2) x)
        ∂(Measure.dirac ())) ^ (1 / 2 : ℝ) := by
  obtain ⟨h0, h1⟩ := hθ
  have hsq : ((1 - θ) / 2 * 1 + (1 - (1 - θ) / 2) * 1 - 4 * ((1 - θ) / 2) * (1 - (1 - θ) / 2)) =
      θ ^ 2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ScoringRisk, BayesScore, integral_dirac]
    rcases eq_or_lt_of_le h0 with hz | hz
    · subst hz; norm_num
    · have hneg : (1 - θ) / 2 - 1 / 2 < 0 := by linarith
      simp only [lt_irrefl, if_false, le_refl, if_true, hneg, not_le.mpr hneg]
      ring
  · simp only [ExpectedPhiLoss, PhiLossPointwise, integral_dirac, neg_zero, add_zero]
    have hm : min ((1 - θ) / 2) (1 - (1 - θ) / 2) = (1 - θ) / 2 := min_eq_left (by linarith)
    rw [hm]
    norm_num
    ring
  · simp only [ExpectedPhiLoss, PhiLossPointwise, integral_dirac, neg_zero, add_zero, one_pow]
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq h0]; ring
  · simp only [ExpectedPhiLoss, PhiLossPointwise, integral_dirac, neg_zero, add_zero]
    norm_num
    have hsq' : 1 - 4 * ((1 - θ) / 2) * (1 - (1 - θ) / 2) = θ ^ 2 := by
      ring
    rw [hsq', ← Real.sqrt_eq_rpow, Real.sqrt_sq h0]
