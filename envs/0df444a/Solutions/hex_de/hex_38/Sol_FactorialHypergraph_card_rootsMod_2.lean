-- Prove2me | solution 2 for FactorialHypergraph.card_rootsMod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:45:58.37186+00:00
-- url     : https://prove2.me/submissions/488f32ef-3e9b-4af5-a9c1-4f6af6953869

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem rootsMod5_aux : rootsMod 5 = {1} := by
  ext x
  simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  revert x
  decide

theorem rootsMod_zero_or_two_aux (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rootsMod p).card = 0 ∨ (rootsMod p).card = 2 := by
  by_cases hne : (rootsMod p).Nonempty
  · right
    obtain ⟨r, hr⟩ := hne
    simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hneq : r ≠ -3 - r := by
      intro h
      have h2 : 2 * r + 3 = 0 := by linear_combination h
      have h5 : (5 : ZMod p) = 0 := by linear_combination (2 * r + 3) * h2 - 4 * hr
      have h5' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h5
      rw [ZMod.natCast_eq_zero_iff] at h5'
      have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num : (5:ℕ).Prime)).1 h5'
      exact hp5 this
    have hset : rootsMod p = {r, -3 - r} := by
      ext s
      simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hs
        have : (s - r) * (s - (-3 - r)) = 0 := by linear_combination hs - hr
        rcases mul_eq_zero.1 this with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl)
        · exact hr
        · linear_combination hr
    rw [hset, Finset.card_pair hneq]
  · left
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)

theorem rootsMod_sq_aux (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rootsMod p).card = 2 ↔ IsSquare (5 : ZMod p) := by
  constructor
  · intro hc
    have hne : (rootsMod p).Nonempty := by
      rw [← Finset.card_pos, hc]; norm_num
    obtain ⟨r, hr⟩ := hne
    simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨2 * r + 3, by linear_combination (-4) * hr⟩
  · rintro ⟨s, hs⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h')
    have hroot : (s - 3) / 2 ∈ rootsMod p := by
      simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and]
      field_simp
      linear_combination (-1 : ZMod p) * hs
    rcases rootsMod_zero_or_two_aux p hp2 hp5 with h0 | h2'
    · rw [Finset.card_eq_zero] at h0; rw [h0] at hroot; simp at hroot
    · exact h2'

theorem solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((rootsMod p).card : ℤ) = legendreSym p 5 + 1 := by
  by_cases hp5 : p = 5
  · subst hp5
    rw [rootsMod5_aux]
    have h0 : legendreSym 5 5 = 0 := by
      rw [legendreSym.eq_zero_iff]; exact_mod_cast ZMod.natCast_self 5
    rw [h0]; simp
  · have h50 : ((5 : ℤ) : ZMod p) ≠ 0 := by
      intro h
      have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hp5 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num : (5:ℕ).Prime)).1 h')
    have e5 : ((5 : ℤ) : ZMod p) = (5 : ZMod p) := by norm_cast
    by_cases hsq : IsSquare (5 : ZMod p)
    · have hl : legendreSym p 5 = 1 := (legendreSym.eq_one_iff p h50).2 (by rw [e5]; exact hsq)
      rw [hl, (rootsMod_sq_aux p hp2 hp5).2 hsq]; norm_num
    · have hl : legendreSym p 5 = -1 := (legendreSym.eq_neg_one_iff p).2 (by rw [e5]; exact hsq)
      have hc : (rootsMod p).card = 0 := by
        rcases rootsMod_zero_or_two_aux p hp2 hp5 with h | h
        · exact h
        · exact absurd ((rootsMod_sq_aux p hp2 hp5).1 h) hsq
      rw [hl, hc]; norm_num

