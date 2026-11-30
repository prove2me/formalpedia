-- Prove2me | solution 1 for FoundationsML.ModelSelection.hinge_loss_excess_error_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:54:19.952412+00:00
-- url     : https://prove2.me/submissions/29378c97-3509-4f33-ac0c-b585f0f877f2

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Theorems.hex_e9.hex_3d.Thm_FoundationsML_ModelSelection_hinge_loss_excess_error_bound
import Theorems.hex_ea.hex_bc.Thm_FoundationsML_ModelSelection_hinge_phi_loss_pointwise_min

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) h - ∫ x, 2 * min (η x) (1 - η x) ∂DX := by
  classical
  set g : X → ℝ := fun x => if η x ≤ 1 - η x then -1 else 1 with hg
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_le hη_meas (measurable_const.sub hη_meas))
      measurable_const measurable_const
  have hval : ∀ x, PhiLossPointwise η (fun t => max 0 (1 + t)) x (g x) =
      2 * min (η x) (1 - η x) := by
    intro x
    unfold PhiLossPointwise
    simp only [hg]
    split_ifs with hle
    · rw [min_eq_left hle]; norm_num; ring
    · rw [not_le] at hle
      rw [min_eq_right hle.le]; norm_num; ring
  have hmin : ∀ x u, PhiLossPointwise η (fun t => max 0 (1 + t)) x (g x) ≤
      PhiLossPointwise η (fun t => max 0 (1 + t)) x u := by
    intro x u
    rw [hval]
    exact (hinge_phi_loss_pointwise_min (η x) (hη x)).1 u
  have hsm : Measurable (fun x => 2 * min (η x) (1 - η x)) :=
    (hη_meas.min (measurable_const.sub hη_meas)).const_mul 2
  have hgi : Integrable (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (g x)) DX := by
    simp_rw [hval]
    refine (integrable_const (2 : ℝ)).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h0 := (hη x).1
    have h1 := (hη x).2
    have hm0 : 0 ≤ min (η x) (1 - η x) := le_min h0 (by linarith)
    have hm1 : min (η x) (1 - η x) ≤ 1 := (min_le_left _ _).trans h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have key := hinge_loss_excess_error_bound DX η hη_meas hη g hgm hmin hgi h hh_meas hh_int
  have he : ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) g =
      ∫ x, 2 * min (η x) (1 - η x) ∂DX := by
    unfold ExpectedPhiLoss
    exact integral_congr_ae (Filter.Eventually.of_forall hval)
  rw [he] at key
  exact key
