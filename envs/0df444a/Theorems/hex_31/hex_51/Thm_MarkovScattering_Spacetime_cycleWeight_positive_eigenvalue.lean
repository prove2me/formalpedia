-- Prove2me | Theorems.hex_31.hex_51.Thm_MarkovScattering_Spacetime_cycleWeight_positive_eigenvalue
-- name    : MarkovScattering.Spacetime.cycleWeight_positive_eigenvalue
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:05:29.075332+00:00
-- url     : https://prove2.me/theorems/31519fbb-7bdc-525a-be1e-3a756368f0c8
-- title:
--   Positive eigenfunctions identify the biased-cycle energy
-- statement:
--   For the unnormalized biased walk on a cycle of positive finite length, suppose a real eigenvalue E admits an eigenfunction positive at every state. Then E = exp(η) + exp(−η), where η is the common edge tilt.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L71-L89

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleWeight_positive_eigenvalue (n : ℕ) [NeZero n] (η E : ℝ)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 < f x)
    (heigen : ∀ x, ∑ y : ZMod n, cycleWeight n η x y * f y = E * f x) :
    E = cycleEnergy η := by sorry
