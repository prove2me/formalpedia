-- Prove2me | Theorems.hex_0b.hex_a6.Thm_Stein2026BC_theorem_5_measure
-- name    : Stein2026BC.theorem_5_measure
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:00:44.793334+00:00
-- url     : https://prove2.me/theorems/0ba61f2f-0525-5d46-a2ae-5af24753ee61
-- title:
--   Theorem 5 on probability spaces: Switch on Failure with a Blackwell-Cover tie-break
-- statement:
--   With the first point drawn from a uniformly chosen space, the second from the same space after a hit and from the other space after a miss, and a Theorem 1 guess breaking ties, the success probability is (1/4)(1 + a - b)^2 (2 - (a - b)).
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Theorem 5

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem theorem_5_measure {Ω : Fin 2 → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)] (A : ∀ t, Set (Ω t))
    (hA : ∀ t, MeasurableSet (A t)) :
    ∑ t : Fin 2, (1 / 2 : ℝ) *
        ∫ x₁, ((A t).indicator (fun _ =>
            ∫ x₂, ((A t).indicator (fun _ => hit t) x₂ +
              (A t)ᶜ.indicator (fun _ => oneObsSuccess P A 0) x₂) ∂(P t)) x₁ +
          (A t)ᶜ.indicator (fun _ =>
            ∫ x₂, ((A (other t)).indicator (fun _ => hit (other t)) x₂ +
              (A (other t))ᶜ.indicator (fun _ => oneObsSuccess P A 0) x₂) ∂(P (other t))) x₁)
          ∂(P t) =
      (1 / 4) * (1 + (P 0).real (A 0) - (P 1).real (A 1)) ^ 2 *
        (2 - ((P 0).real (A 0) - (P 1).real (A 1))) := by
  sorry

end Stein2026BC
