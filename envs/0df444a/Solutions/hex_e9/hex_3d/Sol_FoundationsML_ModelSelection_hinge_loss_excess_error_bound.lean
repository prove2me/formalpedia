-- Prove2me | solution 1 for FoundationsML.ModelSelection.hinge_loss_excess_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:15:21.816857+00:00
-- url     : https://prove2.me/submissions/29f82e8a-e602-4d58-9d3b-2160ec575a32

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_8c.hex_b9.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_v2
import Theorems.hex_f7.hex_00.Thm_FoundationsML_ModelSelection_hinge_loss_surrogate_condition

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η (fun t => max 0 (1 + t)) x (hΦstar x) ≤
      PhiLossPointwise η (fun t => max 0 (1 + t)) x u)
    (hΦstar_int : Integrable
      (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) h -
        ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) hΦstar := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => max 0 (1 + t)) := by
    refine (convexOn_const 0 convex_univ).sup ?_
    exact (convexOn_id convex_univ).add_const 1 |>.congr (fun t _ => by simp [add_comm])
  have hmono : Monotone (fun t : ℝ => max 0 (1 + t)) :=
    fun a b hab => max_le_max le_rfl (by linarith)
  have key := convex_surrogate_bound_v2 DX η hη_meas hη (fun t => max 0 (1 + t)) hconv hmono
    hΦstar hΦstar_meas hΦstar_min hΦstar_int 1 (1 / 2) le_rfl (by norm_num)
    (fun x => hinge_loss_surrogate_condition η x (hη x) (hΦstar x) (hΦstar_min x))
    h hh_meas hh_int
  norm_num at key
  linarith
