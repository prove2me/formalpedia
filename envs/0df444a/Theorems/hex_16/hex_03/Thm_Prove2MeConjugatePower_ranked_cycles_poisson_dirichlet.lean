-- Prove2me | Theorems.hex_16.hex_03.Thm_Prove2MeConjugatePower_ranked_cycles_poisson_dirichlet
-- name    : Prove2MeConjugatePower.ranked_cycles_poisson_dirichlet
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-02T05:04:21.807782+00:00
-- url     : https://prove2.me/theorems/16038b6e-067c-5eda-93d6-2e3d2bc7ac64
-- title:
--   Conjecture 2 — Ranked normalized cycles converge to PD(1)
-- statement:
--   For every bounded continuous real test function on countable real sequences with the product topology, its expectation on the descending, normalized and zero-padded cycle lengths converges to its expectation on the Poisson–Dirichlet(1) law. The latter is defined by ranking the stick masses obtained by independent uniform fractions of the remaining mass. [Original source](https://ems.press/content/serial-article-files/53596?nt=1#page=66) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/feray-conjugate-power-word/PROOF.md)
-- source:
--   Valentin Féray, Words in random permutations, Oberwolfach Report 2/2026, Problem 5, pp. 146–147, https://ems.press/content/serial-article-files/53596?nt=1#page=66

import Definitions.hex_a0.hex_75.Def_Prove2MeConjugatePower

open Prove2MeConjugatePower
open scoped BigOperators

theorem Prove2MeConjugatePower.ranked_cycles_poisson_dirichlet (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Filter.Tendsto (fun n : ℕ => ∑ π : Perm (n+1), wordMass (n+1) π * f (rankedCycles n π))
      Filter.atTop
      (nhds (∫ u, f (rankedSticks u)
        ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => unitUniform)))) := by sorry
