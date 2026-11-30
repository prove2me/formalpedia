-- Prove2me | Theorems.hex_0e.hex_83.Thm_paired_capacity_intersection_is_at_most_one_above_capacity_threshold
-- name    : paired_capacity_intersection_is_at_most_one_above_capacity_threshold
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:41:22.27601+00:00
-- url     : https://prove2.me/theorems/0e838d50-dab7-5b3c-9ce2-817d8132efea
-- title:
--   Sharp one-coordinate slack in paired-capacity overlap
-- statement:
--   For positive capacities c_i and common quota A>T/2, each allocation assigns x_i and c_i−x_i to the two sides. With k the minimum number of pairs whose capacity reaches 2A−T, the minimum size of the intersection of the two coordinate supports is either k or k+1. For every k≥1, k+1 unit capacities and quota k+1/4 require k+1 shared coordinates.
-- source:
--   Formalized research result, inventory entry S03-08.

import Definitions.hex_1e.hex_07.Def_B66S0308
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
open PairedCapacity

theorem paired_capacity_intersection_is_at_most_one_above_capacity_threshold (n k : ℕ) (p : Instance n) (K : Finset (Fin n)) (hK : K.card=k) (hC : deficit p≤∑ j∈K,p.capacity j) (need : CapacityThreshold p k) : (∀ q : Instance n, Configuration p q → k≤q.intersectionSize) ∧ (∃ q : Instance n, Configuration p q ∧ q.intersectionSize≤k+1) ∧ (∀ k : ℕ, 0<k → ∃ p : Instance (k+1), (∀ j,p.capacity j=1) ∧ p.quota=(k:ℝ)+1/4 ∧ p.intersectionSize=k+1 ∧ ∀ q : Instance (k+1), Configuration p q → k+1≤q.intersectionSize) := by sorry
