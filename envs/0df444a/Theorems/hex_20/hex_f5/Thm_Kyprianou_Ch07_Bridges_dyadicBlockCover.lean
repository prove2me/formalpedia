-- Prove2me | Theorems.hex_20.hex_f5.Thm_Kyprianou_Ch07_Bridges_dyadicBlockCover
-- name    : Kyprianou.Ch07.Bridges.dyadicBlockCover
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:29:41.128482+00:00
-- url     : https://prove2.me/theorems/20f5c36f-8b52-525e-8e97-ce64bc38bab0
-- title:
--   Dyadic multiples cover every integer at least the block size
-- statement:
--   The first dyadic multiple strictly exceeding the integer gives its preceding dyadic interval.
-- source:
--   Kesten (1970), Lemma 3, dyadic blocking argument.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.dyadicBlockCover (k n : Nat) (hk : 0 < k) (hn : k ≤ n) :
    ∃ j : Nat, 2^j*k ≤ n ∧ n < 2^(j+1)*k := by
  sorry
