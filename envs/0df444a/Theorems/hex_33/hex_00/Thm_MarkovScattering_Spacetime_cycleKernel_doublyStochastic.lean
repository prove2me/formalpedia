-- Prove2me | Theorems.hex_33.hex_00.Thm_MarkovScattering_Spacetime_cycleKernel_doublyStochastic
-- name    : MarkovScattering.Spacetime.cycleKernel_doublyStochastic
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:05:28.813173+00:00
-- url     : https://prove2.me/theorems/33006035-b2f2-5f2f-888a-7c2d97e20e14
-- title:
--   The normalized biased-cycle kernel is doubly stochastic
-- statement:
--   On a cycle of any positive finite length, give the forward and backward edges weights exp(η) and exp(−η) and add their contributions if the destinations coincide. Dividing by their sum gives nonnegative entries with every row sum and every column sum equal to one, for every real tilt η.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L48-L63

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleKernel_doublyStochastic (n : ℕ) [NeZero n] (η : ℝ) :
    (∀ x y, 0 ≤ cycleKernel n η x y) ∧
    (∀ x, ∑ y : ZMod n, cycleKernel n η x y = 1) ∧
    (∀ y, ∑ x : ZMod n, cycleKernel n η x y = 1) := by sorry
