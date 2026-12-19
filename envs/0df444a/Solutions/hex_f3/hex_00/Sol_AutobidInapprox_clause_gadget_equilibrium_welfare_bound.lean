-- Prove2me | solution 1 for AutobidInapprox.clause_gadget_equilibrium_welfare_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:37:14.288222+00:00
-- url     : https://prove2.me/submissions/b65a1a29-dd26-49c7-b200-9c435b3a093d

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget
import Theorems.hex_78.hex_07.Thm_AutobidInapprox_clause_gadget_equilibrium_share

noncomputable section
open Classical
open AutobidInapprox

namespace CGW2

variable (k : ℕ) (ε M : ℝ)

lemma one_ne : (1 : Fin (k + 2)) ≠ 0 := by simp

lemma vC0 : (clauseGadget k ε M).val 0 0 = 1 + ε := by simp [clauseGadget]
lemma vC1 : (clauseGadget k ε M).val 0 1 = (1 + ε) / M := by simp [clauseGadget]
lemma vI0 : (clauseGadget k ε M).val 1 0 = 0 := by simp [clauseGadget, one_ne k]
lemma vI1 : (clauseGadget k ε M).val 1 1 = 1 := by simp [clauseGadget, one_ne k]
lemma vL1 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 1 = 0 := by simp [clauseGadget, h0, h1]

end CGW2

theorem solution (k : ℕ) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ)
    (heq : (clauseGadget k ε M).IsEquilibrium m x) :
    (clauseGadget k ε M).welfare x ≤ 1 + ε + (1 + ε) / M + (clauseGadget k ε M).price m 0 0 := by
  set I := clauseGadget k ε M with hI
  obtain ⟨hx00, hshare⟩ := clause_gadget_equilibrium_share k ε M hε hM m x heq
  obtain ⟨-, hxb, -, hfull, -, -⟩ := heq
  have hM0 : 0 < M := by linarith
  -- nobody but `C` gets any of item 0
  have hxO0 : ∀ i, i ≠ 0 → x i 0 = 0 := by
    intro i h0
    have hle := (hfull 0).1
    have hsplit : ∑ i', x i' 0 = x 0 0 + ∑ i' ∈ Finset.univ.erase 0, x i' 0 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    have hrest : ∑ i' ∈ Finset.univ.erase 0, x i' 0 ≤ 0 := by linarith
    have hnn : ∀ i' ∈ Finset.univ.erase 0, 0 ≤ x i' 0 := fun i' _ => (hxb i' 0).1
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hrest
      (Finset.sum_nonneg hnn)) i (by simp [h0])
    exact this
  -- item 1: the incumbent receives at most `1 - x_{C,1}`
  have hx11 : x 1 1 ≤ 1 - x 0 1 := by
    have hle := (hfull 1).1
    have h2 : x 0 1 + x 1 1 ≤ ∑ i, x i 1 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (s := {0, 1}) (t := Finset.univ)
        (f := fun i => x i 1) (Finset.subset_univ _) (fun i _ _ => (hxb i 1).1)
      rwa [Finset.sum_pair (CGW2.one_ne k).symm] at this
    linarith
  have hW : I.welfare x = (1 + ε) + x 0 1 * ((1 + ε) / M) + x 1 1 := by
    unfold Instance.welfare
    rw [Finset.sum_eq_add 0 1 (CGW2.one_ne k).symm ?_ (by simp) (by simp)]
    · simp only [Fin.sum_univ_two]
      rw [hx00, hxO0 1 (CGW2.one_ne k), CGW2.vC0, CGW2.vC1, CGW2.vI0, CGW2.vI1]
      ring
    · intro c _ hc
      simp only [Fin.sum_univ_two]
      rw [hxO0 c hc.1, CGW2.vL1 k ε M c hc.1 hc.2]
      ring
  have hp0 : 0 ≤ I.price m 0 0 := by
    have : I.effReserve 0 0 = 0 := by simp [Instance.effReserve, hI, clauseGadget]
    unfold Instance.price; rw [this]; exact le_max_left _ _
  have hy1 : x 0 1 ≤ 1 := (hxb 0 1).2
  have hy0 : 0 ≤ x 0 1 := (hxb 0 1).1
  have hq : 0 ≤ (1 + ε) / M := by positivity
  have hyq : x 0 1 * ((1 + ε) / M) ≤ (1 + ε) / M := by nlinarith
  rw [hW]
  rcases hshare with h | h
  · linarith
  · rw [h] at hx11 ⊢; linarith
