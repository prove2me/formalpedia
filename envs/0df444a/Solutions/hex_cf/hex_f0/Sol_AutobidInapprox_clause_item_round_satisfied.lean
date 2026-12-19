-- Prove2me | solution 1 for AutobidInapprox.clause_item_round_satisfied
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:03:32.630032+00:00
-- url     : https://prove2.me/submissions/f33df989-69bb-4f1e-8409-7b7b10205af1

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Theorems.hex_bb.hex_be.Thm_AutobidInapprox_clause_item_round

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (j : S)
    (C : N) (A : Finset N) (ε : ℝ) (hε : 0 < ε) (hM : 1 ≤ I.M) (hC : I.val C j = 1 + ε)
    (hCA : C ∉ A) (hA : ∀ a ∈ A, I.val a j = 1 / I.M) (h0 : ∀ i, i ≠ C → i ∉ A → I.val i j = 0)
    (m : N → ℝ) (hm : ∀ i, 1 ≤ m i ∧ m i ≤ I.M) (x : N → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (htop : ∀ i, 0 < x i → I.IsTopBid m i j) (hsum : ∑ i, x i = 1)
    (a : N) (ha : a ∈ A) (hma : m a = I.M) :
    x C = 1 ∧ ∑ i, x i * I.highestOther m i j = 1 := by
  obtain ⟨hxC, hxO, hle, -⟩ :=
    clause_item_round I j C A ε hε hM hC hCA hA h0 m hm x hx0 htop hsum
  refine ⟨hxC, le_antisymm hle ?_⟩
  have hsingle : ∑ i, x i * I.highestOther m i j = I.highestOther m C j := by
    rw [Finset.sum_eq_single C (fun b _ hb => by rw [hxO b hb, zero_mul]) (by simp), hxC, one_mul]
  rw [hsingle]
  have haC : a ≠ C := fun h => hCA (h ▸ ha)
  have hbid : I.bid m a j = 1 := by
    unfold Instance.bid
    rw [hma, hA a ha]
    field_simp
  have : I.bid m a j ≤ I.highestOther m C j :=
    (Finset.le_fold_max _).2 (Or.inr ⟨a, by simp [haC], le_rfl⟩)
  linarith
