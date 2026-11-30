-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cor42.budget_test_succeeds_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:23:50.660141+00:00
-- url     : https://prove2.me/submissions/e39978ce-7b6c-4861-99e5-b7bb5d866922

import Theorems.hex_dc.hex_c4.Thm_ChenCapacityTerminals_Exact_Cond_conditioned_iff_root_flow

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (b : ℕ → ℕ) (lam R U p : ℝ) (hlam : 0 < lam)
    -- lam is a lower bound for every rooted cut, and R bounds the ratio lam b(X) / f(X)
    (hlow : ∀ X, RootSide G r X → lam ≤ cut G X)
    (hR : ∀ X, RootSide G r X → lam * (mass b X : ℝ) ≤ R * cut G X) (hR1 : 1 ≤ R)
    -- the scale and budget: U ≤ 2 lam and p ≥ 2R
    (hU : 0 ≤ U) (hUl : U ≤ 2 * lam) (hp : 2 * R ≤ p) :
    -- the uncontracted graph is conditioned at rate U / p ...
    Conditioned G r b (U / p) ∧
    -- ... so the one-flow test of Corollary 4.2 succeeds
    ∃ g : ℕ → ℕ → ℝ, (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      ∀ v ∈ G.vertices \ {r},
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = U / p * b v := by
  have hp0 : 0 < p := by linarith
  have hcond : Conditioned G r b (U / p) := by
    intro X hX
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simp [mass]
      unfold cut weight
      apply List.sum_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      split_ifs
      · exact (hV e he).2.2
      · exact le_refl 0
    · have hside : RootSide G r X :=
        ⟨fun x hx => (mem_sdiff.mp (hX hx)).1, hne,
          fun h => (mem_sdiff.mp (hX h)).2 (mem_singleton_self r)⟩
      have h1 := hR X hside
      have hm : (0 : ℝ) ≤ mass b X := Nat.cast_nonneg _
      have hc : 0 ≤ cut G X := le_trans hlam.le (hlow X hside)
      -- U / p * b(X) ≤ (2 lam) / (2 R) * b(X) = lam b(X) / R ≤ f(X)
      rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
      have h2 : U * (mass b X : ℝ) ≤ 2 * lam * mass b X := mul_le_mul_of_nonneg_right hUl hm
      have h3 : 2 * R * cut G X ≤ p * cut G X := mul_le_mul_of_nonneg_right hp hc
      nlinarith
  exact ⟨hcond, (Cond.conditioned_iff_root_flow G r hV hloop hr b (U / p)
    (div_nonneg hU hp0.le)).mp hcond⟩
