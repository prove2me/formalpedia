-- Prove2me | Theorems.hex_10.hex_76.Thm_Prove2MeTwoLonelyRunnerInsertions_simultaneous_acceleration
-- name    : Prove2MeTwoLonelyRunnerInsertions.simultaneous_acceleration
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:51:00.518774+00:00
-- url     : https://prove2.me/theorems/1076d4ad-8218-57e7-9526-16218710f46d
-- title:
--   The same separation after two additions to an accelerated base
-- statement:
--   For each valid simultaneous acceleration of the speeds 1 through p−1, and any two positive integer extras, some time in the same closed interval gives separation at least 1/(p+2) for every accelerated and added speed. [Original source](https://zenodo.org/records/8275490) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lonely-runner-two-insertions/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/LonelinessTwoInsertions.lean)
-- source:
--   Goddyn and Wong, Tight instances of the lonely runner, simultaneous acceleration family, https://zenodo.org/records/8275490

import Definitions.hex_c0.hex_59.Def_Prove2MeTwoLonelyRunnerInsertions

open Prove2MeTwoLonelyRunnerInsertions

open scoped BigOperators

theorem Prove2MeTwoLonelyRunnerInsertions.simultaneous_acceleration (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c)
    (m : Fin (p-1) → ℕ) (hm : ValidAcceleration p m) :
    ∃ t ∈ window p, delay p ≤ phaseDistance ((b : ℝ)*t) ∧
      delay p ≤ phaseDistance ((c : ℝ)*t) ∧
      ∀ i, delay p ≤ phaseDistance (((i.val+1)*m i : ℕ)*t) := by sorry
