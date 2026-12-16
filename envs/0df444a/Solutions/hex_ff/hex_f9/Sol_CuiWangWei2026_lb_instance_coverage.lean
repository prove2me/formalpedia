-- Prove2me | solution 1 for CuiWangWei2026.lb_instance_coverage
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:34:22.028845+00:00
-- url     : https://prove2.me/submissions/6d1c4d48-33fd-4b34-9f55-e78201d2864b

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (n m : ℕ) (high : Fin n → Fin m → Bool) :
    IsWeightedCoverage (lbVal n m high) := by
  refine ⟨m, fun _ => 1, fun i g => if high i g then Finset.univ else Finset.univ.erase g, fun _ => zero_le_one, ?_⟩
  intro i S
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, lbVal]
  by_cases h0 : S = ∅
  · subst h0; simp
  rw [if_neg h0]
  by_cases h1 : S.card = 1
  · rw [if_pos h1]
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.singleton_biUnion, Finset.mem_singleton, exists_eq_left]
    by_cases hh : high i g = true
    · simp [hh]
    · rw [if_neg hh, if_neg hh]
      rw [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ, Fintype.card_fin]
      have : 1 ≤ m := by have := g.2; omega
      push_cast [this]; ring
  · rw [if_neg h1]
    have h2 : 1 < S.card := by
      have := (Finset.nonempty_iff_ne_empty.mpr h0).card_pos; omega
    have : S.biUnion (fun g => if high i g = true then Finset.univ else Finset.univ.erase g) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro f
      obtain ⟨h, hS, hne⟩ := Finset.exists_mem_ne h2 f
      rw [Finset.mem_biUnion]
      refine ⟨h, hS, ?_⟩
      split_ifs
      · exact Finset.mem_univ f
      · exact Finset.mem_erase.mpr ⟨fun e => hne e.symm, Finset.mem_univ f⟩
    rw [this, Finset.card_univ, Fintype.card_fin]


