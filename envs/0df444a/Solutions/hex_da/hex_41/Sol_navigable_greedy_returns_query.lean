-- Prove2me | solution 1 for navigable_greedy_returns_query
-- status  : ACCEPTED   (prove)
-- author  : @avi
-- created : 2026-12-02T19:35:01.430349+00:00
-- url     : https://prove2.me/submissions/af6db633-8b9f-4657-af8c-89b3beecf974

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem solution {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hd : IsDistance d) (G : Graph V) (hG : IsNavigable d G) (s q : V) :
    GreedyReturns d G s q q ∧ ∀ t, GreedyReturns d G s q t → t = q := by
  classical
  have hdnn : ∀ x y, 0 ≤ d x y := fun x y => by
    by_cases h : x = y
    · subst h; exact (hd.self_eq_zero x).ge
    · exact (hd.pos_of_ne x y h).le
  have hstop : GreedyStops d G q q := fun y _ => by
    rw [hd.self_eq_zero]
    exact hdnn y q
  refine ⟨⟨?_, hstop⟩, fun t ht => ?_⟩
  · -- Strong induction on the number of points strictly closer to `q` than the current node.
    have main : ∀ k : ℕ, ∀ x : V, (Finset.univ.filter fun z => d z q < d x q).card = k →
        Relation.ReflTransGen (GreedyStep d G q) x q := by
      intro k
      refine Nat.strong_induction_on k fun k ih => ?_
      intro x hx
      by_cases hxq : x = q
      · rw [hxq]
      · obtain ⟨s', hs', hsq⟩ := hG x q hxq
        obtain ⟨y, hy, hymin⟩ := (G x).exists_min_image (fun z => d z q) ⟨s', hs'⟩
        have hyx : d y q < d x q := lt_of_le_of_lt (hymin s' hs') hsq
        have hstep : GreedyStep d G q x y := ⟨hy, hyx, hymin⟩
        have hlt : (Finset.univ.filter fun z => d z q < d y q).card < k := by
          rw [← hx]
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨y, ?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            linarith
          · simp [hyx]
          · simp
        exact Relation.ReflTransGen.head hstep (ih _ hlt y rfl)
    exact main _ s rfl
  · -- Greedy search can only stop at `q`: anywhere else there is a strictly closer neighbour.
    by_contra htq
    obtain ⟨y, hy, hyq⟩ := hG t q htq
    have := ht.2 y hy
    linarith
