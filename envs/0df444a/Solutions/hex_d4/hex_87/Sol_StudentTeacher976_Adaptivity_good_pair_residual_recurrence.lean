-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.good_pair_residual_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:35:28.414228+00:00
-- url     : https://prove2.me/submissions/f278375d-864e-4597-a343-31cfd2da5284

import Theorems.hex_b4.hex_32.Thm_StudentTeacher976_Adaptivity_good_pair_degree_bound
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped Classical
open StudentTeacher976.Adaptivity

/-- The exact residual-set recurrence in §3.1, p.20, before the geometric iteration. -/
theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (hku : k ≤ U.card)
    (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    ∃ S ⊆ U, S.card = k - 1 ∧
      k * (U \ (U.filter fun x => x ∉ S ∧ G S x)).card ≤
        (k - 1) * U.card + (k - 1) := by
  classical
  obtain ⟨S, hSU, hS, hdegree⟩ := good_pair_degree_bound U k hk hku G hgood
  have hcard := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun x => x ∉ S ∧ G S x) U)
  have hsum : U.card - k + 1 + (k - 1) = U.card := by omega
  refine ⟨S, hSU, hS, ?_⟩
  nlinarith [Nat.sub_add_cancel hk]
