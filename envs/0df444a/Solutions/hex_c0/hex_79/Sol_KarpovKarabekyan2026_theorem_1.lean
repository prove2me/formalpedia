-- Prove2me | solution 1 for KarpovKarabekyan2026.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T08:22:43.810867+00:00
-- url     : https://prove2.me/submissions/13fcdb8c-6c94-46a1-8b3c-5a01f8f1c4a6

import Theorems.hex_2a.hex_c8.Thm_KarpovKarabekyan2026_reduction
import Theorems.hex_55.hex_93.Thm_KarpovKarabekyan2026_balance_lemma
import Theorems.hex_d3.hex_62.Thm_KarpovKarabekyan2026_two_ladder_criterion
import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKTheorem1Aux

open KarpovKarabekyan2026

lemma length_filter_eq_sum (p : ℕ → Prop) [DecidablePred p] (l : List ℕ) :
    (l.filter (fun x => decide (p x))).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [List.filter_cons, h, ih]; ring
    · simp [List.filter_cons, h, ih]

lemma mod4_zero_of_even (x : ℕ) (h : Even x) (h2 : ¬ x % 4 = 2) : 4 ∣ x := by
  obtain ⟨k, rfl⟩ := h
  omega

/-- Main step: a basic pattern given as `List.ofFn m`, with its special levels `p < q`. -/
lemma basic_ofFn {T : ℕ} (m : Fin T → ℕ) (hB : IsBasic (List.ofFn m)) (p q : Fin T)
    (hpq : p < q) (hS : univ.filter (fun k : Fin T => m k % 4 = 2) = {p, q}) :
    IsCHPattern (List.ofFn m) := by
  have hpos : ∀ k, 0 < m k := fun k => (hB.1 (m k) (by simp)).1
  have heven : ∀ k, Even (m k) := fun k => (hB.1 (m k) (by simp)).2
  have hp : m p % 4 = 2 := by
    have : p ∈ univ.filter (fun k : Fin T => m k % 4 = 2) := by rw [hS]; simp
    simpa using this
  have hq : m q % 4 = 2 := by
    have : q ∈ univ.filter (fun k : Fin T => m k % 4 = 2) := by rw [hS]; simp
    simpa using this
  have hrest : ∀ f : Fin T → ℕ, (∀ k, ¬ m k % 4 = 2 → 4 ∣ f k) →
      4 ∣ ∑ k ∈ univ.filter (fun k : Fin T => ¬ m k % 4 = 2), f k := by
    intro f hf
    apply Finset.dvd_sum
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    exact hf k hk
  -- the total is a multiple of 4
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun k : Fin T => m k % 4 = 2) m
  rw [hS, Finset.sum_pair hpq.ne] at hsplit
  obtain ⟨t, ht⟩ := hrest m (fun k hk => mod4_zero_of_even _ (heven k) hk)
  obtain ⟨u, hu⟩ : ∃ u, ∑ k, m k = 4 * u := ⟨(m p + m q) / 4 + t, by omega⟩
  obtain ⟨c, hv, hne⟩ := balance_lemma T u m hB hu p q hpq hp hq
  -- the `B`-total is `2 mod 4`
  have hBsplit : sumB m c = ((if c p = false then m p else 0) + (if c q = false then m q else 0))
      + ∑ k ∈ univ.filter (fun k : Fin T => ¬ m k % 4 = 2),
          (if c k = false then m k else 0) := by
    unfold sumB
    rw [Finset.sum_filter,
      ← Finset.sum_filter_add_sum_filter_not univ (fun k : Fin T => m k % 4 = 2), hS,
      Finset.sum_pair hpq.ne]
  obtain ⟨t', ht'⟩ := hrest (fun k => if c k = false then m k else 0) (fun k hk => by
    by_cases h : c k = false
    · simp only [h, if_true]; exact mod4_zero_of_even _ (heven k) hk
    · simp only [h, if_false]; exact dvd_zero 4)
  have hβ : sumB m c % 4 = 2 := by
    rw [hBsplit, ht']
    cases hcp : c p <;> cases hcq : c q <;> simp_all <;> omega
  have hAB : sumA m c + sumB m c = 4 * u := by
    unfold sumA sumB
    rw [← hu, ← Finset.sum_filter_add_sum_filter_not univ (fun k : Fin T => c k = true)]
    congr 2
    ext k; simp
  have hα : sumA m c % 4 = 2 := by omega
  exact two_ladder_criterion T u m hpos heven hu c hv hα hβ

lemma basic_is_CH (L : List ℕ) (hB : IsBasic L) : IsCHPattern L := by
  set T := L.length
  let m : Fin T → ℕ := fun k => L.get k
  have hL : List.ofFn m = L := List.ofFn_get L
  rw [← hL] at hB ⊢
  have hcard : (univ.filter (fun k : Fin T => m k % 4 = 2)).card = 2 := by
    have h2 := hB.2
    rw [length_filter_eq_sum (fun x => x % 4 = 2), List.map_ofFn, List.sum_ofFn] at h2
    rw [Finset.card_filter]
    exact h2
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hxy with h | h
  · exact basic_ofFn m hB x y h hS
  · exact basic_ofFn m hB y x h (by rw [hS, Finset.pair_comm])

end KKTheorem1Aux

open KarpovKarabekyan2026 KKTheorem1Aux in
theorem solution (L : List ℕ) (hL : L ≠ []) (hpos : ∀ x ∈ L, 0 < x) (heven : ∀ x ∈ L, Even x)
    (hI : Even (index L)) (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) : Attainable n L :=
  reduction basic_is_CH L hL hpos heven hI n hn hn3
