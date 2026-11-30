-- Prove2me | solution 1 for actuarial_f_expected_max_vs_max_expected
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-26T20:36:50.6657+00:00
-- url     : https://prove2.me/submissions/e6df6121-9275-4807-b80d-b51b0aec432e

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_f1.hex_cf.Def_actuarial_f_awardBase
import Definitions.hex_cb.hex_26.Def_actuarial_f_expect

open ActuarialUnderpinsF

theorem solution (n h : ℕ)
    (p : ℕ → ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (hp : ∀ z ∈ Finset.range n, ∀ i ∈ Finset.range (h+1),
      ∀ j ∈ Finset.range (h+1), 0 ≤ p z i j) :
    max (expect n h p (fun z i j => a z))
        (expect n h p (fun z i j => b z)) ≤
      expect n h p (fun z i j => awardBase a b z) := by
  have sle : ∀ (s : Finset ℕ) (f g : ℕ → ℝ), (∀ x ∈ s, f x ≤ g x) → s.sum f ≤ s.sum g := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact add_le_add (hfg a (Finset.mem_insert_self a s)) (ih fun x hx => hfg x (Finset.mem_insert_of_mem hx))
  unfold expect ActuarialJointD.expect
  apply max_le
  · apply sle; intro z hz
    apply sle; intro i hi
    apply sle; intro j hj
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hp z hz i hi j hj)
  · apply sle; intro z hz
    apply sle; intro i hi
    apply sle; intro j hj
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hp z hz i hi j hj)
