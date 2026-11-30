-- Prove2me | solution 1 for BN.sum_sq_sub_sum_sq_le_finset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:28:07.147452+00:00
-- url     : https://prove2.me/submissions/ba5993db-ce4f-4fd2-8934-8397d147c983

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Theorems.hex_6f.hex_0e.Thm_BN_sum_sq_le_card_mul_sum_sq_finset

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BN
theorem _root_.solution {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (hk : 1 ≤ s.card) :
    (∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2 ≤
      (1 - 1 / (s.card : ℝ)) * (∑ i ∈ s, y i) ^ 2 := by
  have hkpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hcs := sum_sq_le_card_mul_sum_sq_finset s y
  have hdiv : (1 / (s.card : ℝ)) * (∑ i ∈ s, y i) ^ 2 ≤ ∑ i ∈ s, y i ^ 2 := by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hkpos).mpr (hcs.trans_eq (mul_comm _ _))
  have hring :
      (1 - 1 / (s.card : ℝ)) * (∑ i ∈ s, y i) ^ 2 =
        (∑ i ∈ s, y i) ^ 2 - (1 / (s.card : ℝ)) * (∑ i ∈ s, y i) ^ 2 := by ring
  rw [hring]
  exact sub_le_sub_left hdiv _
end BN
