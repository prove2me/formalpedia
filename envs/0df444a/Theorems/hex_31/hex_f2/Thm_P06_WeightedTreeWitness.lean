-- Prove2me | Theorems.hex_31.hex_f2.Thm_P06_WeightedTreeWitness
-- name    : P06_WeightedTreeWitness
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:04:45.822237+00:00
-- url     : https://prove2.me/theorems/31f2e070-e119-563a-b127-ccda36240a45
-- title:
--   A weighted binary tree witnesses exactly the thresholds up to its weight
-- statement:
--   For every finite binary tree t with arbitrary natural leaf weights and every natural threshold k, the recursive predicate hasWitness t k holds if and only if k ≤ weight t. The fork witness recurrence uses natural-number subtraction, truncated at zero.
-- source:
--   P06 weighted-witness draft, P06WeightedWitness.hasWitness_iff. Structural induction on the original recursive definitions.

import Definitions.hex_52.hex_88.Def_P06_WeightedTreeWitnessModel

theorem P06_WeightedTreeWitness (t : P06WeightedWitness.Tree) (k : ℕ) : P06WeightedWitness.hasWitness t k ↔ k ≤ P06WeightedWitness.weight t := by sorry
