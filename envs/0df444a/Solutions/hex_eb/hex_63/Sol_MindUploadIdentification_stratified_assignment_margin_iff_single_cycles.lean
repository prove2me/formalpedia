-- Prove2me | solution 1 for MindUploadIdentification.stratified_assignment_margin_iff_single_cycles
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T04:58:25.086159+00:00
-- url     : https://prove2.me/submissions/70be7d2d-4000-436b-857d-beebd46c8e35

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

theorem solution
    (n : Nat) (stratum : Fin n → Nat) (S : Fin n → Fin n → ℝ) (ε : ℝ) :
    let preserves : Equiv.Perm (Fin n) → Prop := fun π => ∀ j, stratum (π j) = stratum j
    let gap : Equiv.Perm (Fin n) → ℝ := fun π =>
      ∑ j, if π j = j then 0 else S j j - S (π j) j - 2 * ε
    (∀ π, preserves π → π ≠ 1 → 0 < gap π) ↔
      (∀ π, preserves π → π.IsCycle → 0 < gap π) := by
  classical
  dsimp only
  let g (p : Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
    if p j = j then 0 else S j j - S (p j) j - 2 * ε
  constructor
  · exact fun h p hp hc => h p hp hc.ne_one
  · intro h p hp hn
    have pos (c : Equiv.Perm (Fin n)) (hc : c ∈ p.cycleFactorsFinset) :
        0 < ∑ j, g c j := by
      apply h c _ (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      intro j
      by_cases hj : j ∈ c.support
      · rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 j hj, hp]
      · rw [Equiv.Perm.notMem_support.mp hj]
    have atPoint (j : Fin n) : ∑ c ∈ p.cycleFactorsFinset, g c j = g p j := by
      by_cases hj : p j = j
      · rw [show g p j = 0 by simp [g, hj]]
        apply Finset.sum_eq_zero
        intro c hc
        by_cases hm : j ∈ c.support
        · exact ((Equiv.Perm.mem_support.mp hm)
            (((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 j hm).trans hj)).elim
        · simp [g, Equiv.Perm.notMem_support.mp hm]
      · rw [Finset.sum_eq_single (p.cycleOf j)]
        · simp [g, Equiv.Perm.cycleOf_apply_self]
        · intro c hc hne
          have hm : j ∉ c.support := fun hmem => hne (Equiv.Perm.cycle_is_cycleOf hmem hc)
          simp [g, Equiv.Perm.notMem_support.mp hm]
        · intro ha
          exact (ha (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
            (Equiv.Perm.mem_support.mpr hj))).elim
    change 0 < ∑ j, g p j
    simp_rw [← atPoint]
    rw [Finset.sum_comm]
    exact Finset.sum_pos pos (Finset.nonempty_iff_ne_empty.mpr
      (fun h0 => hn (Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mp h0)))
