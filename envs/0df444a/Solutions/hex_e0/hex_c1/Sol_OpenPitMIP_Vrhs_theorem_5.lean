-- Prove2me | solution 1 for OpenPitMIP.Vrhs.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:37.946213+00:00
-- url     : https://prove2.me/submissions/e5796337-db4e-4bcb-ad75-9aba541dbc5d

import Mathlib
import Definitions.hex_b4.hex_c3.Def_OpenPitMIP_Vrhs_Setting

open OpenPitMIP.Vrhs

theorem solution {B : Type} [Fintype B] (A : B → B → Prop) (hA : ∀ b, ¬ Relation.TransGen A b b)
    (q : B → ℝ) (hq : ∀ b, 0 < q b) (U : ℝ) (hU : 0 < U) (b : B) (hb : q b ≤ U) :
    ∀ v ∈ MK A q U, ∑ b' ∈ mkRcl A b, q b' * v.2.1 b' ≤ U * v.1 b := by
  intro v hv
  obtain ⟨hcap, hsplit, _, hforce, hnonneg⟩ := hv
  by_cases hfull : v.1 b = 1
  · rw [hfull, mul_one]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_) hcap
    intro i _ _
    exact mul_nonneg (hq i).le (hnonneg i).1
  have hreach (i j : B) (p : Relation.TransGen A i j) (hi : 0 < v.1 i) : v.1 j = 1 := by
    induction p with
    | single hij => exact hforce _ _ hij hi
    | tail _ hjk ih => exact hforce _ _ hjk (by rw [ih]; exact zero_lt_one)
  have hle (i : B) : v.2.1 i ≤ v.1 i := by
    rw [← hsplit i]
    exact le_add_of_nonneg_right (hnonneg i).2
  have hmem : b ∈ mkRcl A b := by simp [mkRcl]
  rw [Finset.sum_eq_single_of_mem b hmem]
  · exact mul_le_mul hb (hle b) (hnonneg b).1 hU.le
  · intro i hi hne
    classical
    have p : Relation.TransGen A i b := (Finset.mem_filter.mp hi).2.resolve_left hne
    have hzero : v.1 i ≤ 0 := le_of_not_gt fun hpos => hfull (hreach i b p hpos)
    rw [le_antisymm ((hle i).trans hzero) (hnonneg i).1, mul_zero]
