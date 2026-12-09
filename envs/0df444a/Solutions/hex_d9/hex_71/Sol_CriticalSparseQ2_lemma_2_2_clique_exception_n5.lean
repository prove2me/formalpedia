-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_2_clique_exception_n5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:31:05.357464+00:00
-- url     : https://prove2.me/submissions/4a9b2317-5eee-4702-ba54-e327af08d4e7

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open CriticalSparseQ2

theorem solution : 3 * (3 - 1) ≤ 2 * (5 - 2) ∧ 5 < 2 * 3 := by
  decide
