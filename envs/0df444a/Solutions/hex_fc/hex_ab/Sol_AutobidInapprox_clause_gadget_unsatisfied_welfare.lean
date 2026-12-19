-- Prove2me | solution 1 for AutobidInapprox.clause_gadget_unsatisfied_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:44:54.59118+00:00
-- url     : https://prove2.me/submissions/7e09596f-2c59-47dd-8fc8-311e5dbd3cc8

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget
import Theorems.hex_f3.hex_00.Thm_AutobidInapprox_clause_gadget_equilibrium_welfare_bound

noncomputable section
open Classical
open AutobidInapprox

theorem solution (k : ℕ) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ)
    (heq : (clauseGadget k ε M).IsEquilibrium m x)
    (hlow : ∀ l : Fin (k + 2), l ≠ 0 → l ≠ 1 → m l < 2) :
    (clauseGadget k ε M).welfare x ≤ 1 + ε + (3 + ε) / M := by
  set I := clauseGadget k ε M with hI
  have hW := clause_gadget_equilibrium_welfare_bound k ε M hε hM m x heq
  have hM0 : 0 < M := by linarith
  have hone : (1 : Fin (k + 2)) ≠ 0 := by simp
  have hres : I.effReserve 0 0 = 0 := by simp [Instance.effReserve, hI, clauseGadget]
  have hbids : ∀ i, i ≠ 0 → I.bid m i 0 ≤ 2 / M := by
    intro i h0
    show m i * I.val i 0 ≤ 2 / M
    by_cases h1 : i = 1
    · subst h1
      have : I.val 1 0 = 0 := by simp [hI, clauseGadget, hone]
      rw [this, mul_zero]; positivity
    · have : I.val i 0 = 1 / M := by simp [hI, clauseGadget, h0, h1]
      rw [this, mul_one_div]
      exact div_le_div_of_nonneg_right (hlow i h0 h1).le hM0.le
  have hho : I.highestOther m 0 0 ≤ 2 / M := by
    unfold Instance.highestOther
    refine (Finset.fold_max_le (2 / M)).2 ⟨by positivity, fun i hi => hbids i ?_⟩
    simp at hi; exact hi
  have hp : I.price m 0 0 ≤ 2 / M := by
    unfold Instance.price; rw [hres]; exact max_le (by positivity) hho
  have : (1 + ε) / M + 2 / M = (3 + ε) / M := by ring
  linarith
