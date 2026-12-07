-- Prove2me | solution 1 for TTIDecodePTAS.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:27:18.718949+00:00
-- url     : https://prove2.me/submissions/13e9af34-4461-47f2-b8c7-c7c8512c504c

import Mathlib
import Definitions.hex_7c.hex_c0.Def_TTIDecodePTAS_Dissection

set_option autoImplicit false

namespace TTI9
open TTIDecodePTAS Finset

theorem line_inj (s0 i0 L c : ℕ) (hL : L = s0 * 2 ^ i0) (hL0 : L ≠ 0) (j j' : ℕ)
    (hj : j < 2 ^ i0) (hj' : j' < 2 ^ i0)
    (h : ((c + j * s0 : ℕ) : ZMod L) = ((c + j' * s0 : ℕ) : ZMod L)) : j = j' := by
  have hs0 : s0 ≠ 0 := by rintro rfl; simp at hL; exact hL0 hL
  rw [ZMod.natCast_eq_natCast_iff] at h
  have h2 : j * s0 ≡ j' * s0 [MOD 2 ^ i0 * s0] := by
    have := Nat.ModEq.add_left_cancel' c h
    rwa [hL, mul_comm s0] at this
  have h3 := Nat.ModEq.mul_right_cancel' hs0 h2
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h3

theorem one_dir {q : ℕ} (s0 i0 L c d : ℕ) [NeZero L] (hL : L = s0 * 2 ^ i0) (e : Err L q)
    (vert : Bool) :
    ∑ j ∈ range (2 ^ i0), tLine s0 c d vert j e ≤ weight e := by
  classical
  have hrw : ∀ j, tLine s0 c d vert j e =
      ∑ i ∈ supp e, if i.1 ∈ (lineVerts s0 c d vert j : Finset (Site L)) then 1 else 0 := by
    intro j
    unfold tLine weight supp restrictTo
    rw [← Finset.card_filter]
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i.1 ∈ (lineVerts s0 c d vert j : Finset (Site L)) <;> simp [hi]
  simp_rw [hrw]
  rw [Finset.sum_comm]
  unfold weight
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.card_filter]
  apply Finset.card_le_one.mpr
  intro j hj j' hj'
  simp only [mem_filter, mem_range, lineVerts, mem_univ, true_and] at hj hj'
  have hL0 : L ≠ 0 := NeZero.ne L
  cases vert
  · simp only [Bool.false_eq_true, if_false] at hj hj'
    exact line_inj s0 i0 L d hL hL0 j j' hj.1 hj'.1 (hj.2.symm.trans hj'.2)
  · simp only [if_true] at hj hj'
    exact line_inj s0 i0 L c hL hL0 j j' hj.1 hj'.1 (hj.2.symm.trans hj'.2)

end TTI9

open TTIDecodePTAS Finset in
theorem solution (q s0 i0 L c d : ℕ) [NeZero L] (hL : L = s0 * 2 ^ i0) (e : Err L q) :
    ∑ vert : Bool, ∑ j ∈ range (2 ^ i0), tLine s0 c d vert j e ≤ 2 * weight e := by
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (TTI9.one_dir s0 i0 L c d hL e true) (TTI9.one_dir s0 i0 L c d hL e false)
