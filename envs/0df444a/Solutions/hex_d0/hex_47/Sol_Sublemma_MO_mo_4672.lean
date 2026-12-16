-- Prove2me | solution 1 for Sublemma.MO.mo_4672
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:21.42829+00:00
-- url     : https://prove2.me/submissions/1b7c1ee3-0424-4f00-98e7-8acbf5561c18

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

set_option autoImplicit false

open Polynomial

theorem solution : ∀ (p : Polynomial ℝ) (a : ℝ), 0 < p.natDegree →
    Set.ncard {x : ℝ | |p.eval x| = a} ≤ 2*p.natDegree := by
  intro p a hp
  let q := p^2 - C (a^2)
  have hpow : (p^2).natDegree = 2*p.natDegree := by rw [natDegree_pow, mul_comm]
  have hlt : (C (a^2) : Polynomial ℝ).natDegree < (p^2).natDegree := by
    rw [natDegree_C,hpow]
    omega
  have hdeg : q.natDegree = 2*p.natDegree := by
    rw [show q = p^2 - C (a^2) from rfl, natDegree_sub_eq_left_of_natDegree_lt hlt, hpow]
  have hq : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hdeg
    omega
  have hs : {x : ℝ | |p.eval x| = a} ⊆ q.rootSet ℝ := by
    intro x hx
    change |p.eval x| = a at hx
    rw [mem_rootSet_of_ne hq]
    change q.eval x = 0
    simp only [q, eval_pow, eval_sub, eval_C]
    rw [← hx, sq_abs, sub_self]
  exact (Set.ncard_le_ncard hs (q.rootSet_finite ℝ)).trans (hdeg ▸ q.ncard_rootSet_le ℝ)
