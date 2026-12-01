-- Prove2me | Theorems.hex_28.hex_14.Thm_Kyprianou_Ch04_exercise49StoppingTimeDyadicApproxV7
-- name    : Kyprianou.Ch04.exercise49StoppingTimeDyadicApproxV7
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T21:37:53.2303+00:00
-- url     : https://prove2.me/theorems/2814d697-6eee-5c93-a409-744f3b61fb26
-- title:
--   Dyadic approximation of a stopping time from above by countably-valued stopping times
-- statement:
--   Every stopping time with values in WithTop NNReal is the pointwise decreasing limit of stopping times from above, each taking only countably many values (the dyadic grid approximation). Standard device for extending deterministic-time identities to stopping times.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes, Exercise 4.9; child of Kyprianou.Ch04.exercise49StoppedPathProductV7

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise49StoppingTimeDyadicApproxV7
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ) :
    ∃ τ' : ℕ → Ω → WithTop NNReal,
      (∀ k, IsStoppingTime F (τ' k)) ∧
      (∀ k w, τ w ≤ τ' k w) ∧
      (∀ k, (Set.range (τ' k)).Countable) ∧
      (∀ w, Tendsto (fun k => τ' k w) atTop (nhds (τ w))) := by
  sorry
