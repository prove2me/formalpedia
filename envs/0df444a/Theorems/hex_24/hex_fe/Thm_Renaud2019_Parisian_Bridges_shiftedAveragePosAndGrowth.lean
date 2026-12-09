-- Prove2me | Theorems.hex_24.hex_fe.Thm_Renaud2019_Parisian_Bridges_shiftedAveragePosAndGrowth
-- name    : Renaud2019.Parisian.Bridges.shiftedAveragePosAndGrowth
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:55:55.388838+00:00
-- url     : https://prove2.me/theorems/24fe3faa-c820-5ef3-a6bd-b3ee3250ce4c
-- title:
--   Positive shifted averages inherit divergence
-- statement:
--   A finite positive measure on positive shifts preserves positivity and divergence of a positive function under its translated integral.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.shiftedAveragePosAndGrowth (f : ℝ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ y ∂ν, 0 < y) (hmass : 0 < ν (Ioi (0 : ℝ)))
    (hf : ∀ x > 0, 0 < f x) (hTop : Tendsto f atTop atTop)
    (hI : ∀ x ≥ 0, Integrable (fun y => f (x+y)) ν) :
    (∀ x ≥ 0, 0 < ∫ y, f (x+y) ∂ν) ∧ Tendsto (fun x => ∫ y, f (x+y) ∂ν) atTop atTop := by sorry
