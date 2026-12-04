-- Prove2me | solution 1 for NondetConn.card_bConn_ones
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:49:56.843458+00:00
-- url     : https://prove2.me/submissions/6e8ce134-a44e-4d56-a531-27628401f26a

import Mathlib
import Definitions.hex_f5.hex_45.Def_NondetConn_bConn

open Equiv Finset

/-- A permutation of `Fin n`, `n ≥ 2`, has a single cycle through every point iff its cycle
type is `{n}`. -/
lemma single_iff_cycleType {n : ℕ} (hn : 2 ≤ n) (σ : Perm (Fin n)) :
    (∀ x y, σ.SameCycle x y) ↔ σ.cycleType = {n} := by
  constructor
  · intro h
    have hne : ∀ y, σ y ≠ y := by
      intro y hy
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      have e0 := (h y ⟨0, by omega⟩).eq_of_left hy
      have e1 := (h y ⟨1, by omega⟩).eq_of_left hy
      exact h01 (e0.symm.trans e1)
    have hsupp : σ.support = univ := by
      ext y; simp [hne y]
    have hc : σ.IsCycle := ⟨⟨0, by omega⟩, hne _, fun y _ => h _ y⟩
    rw [hc.cycleType, hsupp, card_univ, Fintype.card_fin]
  · intro h x y
    have hc : σ.IsCycle := by
      rw [← Perm.card_cycleType_eq_one, h]; rfl
    have hcard : #σ.support = n := by
      rw [← Perm.sum_cycleType, h]; simp
    have hsupp : σ.support = univ := by
      apply eq_univ_of_card; rw [hcard, Fintype.card_fin]
    have hx : x ∈ σ.support := hsupp ▸ mem_univ x
    have hy : y ∈ σ.support := hsupp ▸ mem_univ y
    exact hc.sameCycle (Perm.mem_support.1 hx) (Perm.mem_support.1 hy)

lemma card_single (n : ℕ) (hn : 1 ≤ n) :
    #(univ.filter (fun σ : Perm (Fin n) => ∀ x y, σ.SameCycle x y)) = (n - 1).factorial := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [filter_true_of_mem (fun σ _ x y => by rw [Subsingleton.elim x y])]
    simp
  · rw [filter_congr (fun σ _ => single_iff_cycleType h σ),
      Perm.card_of_cycleType_singleton h (by simp)]
    simp

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      NondetConn.bConn n p.1 p.2)).card
      = n.factorial * (n - 1).factorial := by
  have key : ∀ a : Perm (Fin n), #(univ.filter (fun b => NondetConn.bConn n a b)) =
      (n - 1).factorial := by
    intro a
    rw [← card_single n hn]
    refine card_bij' (fun b _ => a.trans b.symm) (fun σ _ => σ.symm.trans a)
      (hi := fun b hb => ?_) (hj := fun σ hσ => ?_)
      (left_inv := fun b _ => by ext x; simp) (right_inv := fun σ _ => by ext x; simp)
    · simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact hb
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      unfold NondetConn.bConn NondetConn.conn
      have : a.trans (σ.symm.trans a).symm = σ := by ext x; simp
      rw [this]; exact hσ
  rw [card_filter, Fintype.sum_prod_type]
  simp_rw [← card_filter, key, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul]
