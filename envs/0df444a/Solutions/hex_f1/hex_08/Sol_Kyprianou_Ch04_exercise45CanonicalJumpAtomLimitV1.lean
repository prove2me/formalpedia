-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CanonicalJumpAtomLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:25:00.195723+00:00
-- url     : https://prove2.me/submissions/d7b3fd05-e9cb-4cdd-bd3e-d574456f8c02

import Mathlib
open Filter Set Topology
open scoped NNReal
set_option autoImplicit false

/-- Exact retained marks persist in the limiting jump. -/
theorem solution (A : Set (ℝ × ℝ)) (e : ℕ → ℝ)
    (he : Tendsto e atTop (nhds 0))
    (t : NNReal) (J : ℕ → ℝ) (j : ℝ)
    (hJ : Tendsto J atTop (nhds j))
    (hmark : ∀ x : ℝ, ((t : ℝ),x) ∈ A → x ≠ 0)
    (hret : ∀ n x, ((t : ℝ),x) ∈ A → e n ≤ |x| → J n = x)
    (hzero : ∀ n, (∀ x, ((t : ℝ),x) ∈ A → |x| < e n) → J n = 0) :
    ∀ x : ℝ, ((t : ℝ),x) ∈ A ↔ j = x ∧ x ≠ 0 := by
  have hEq (x : ℝ) (hx : ((t : ℝ),x) ∈ A) : j = x := by
    have hxpos : 0 < |x| := abs_pos.mpr (hmark x hx)
    have hconst : Tendsto J atTop (nhds x) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [he.eventually (Iio_mem_nhds hxpos)] with n hn
      exact (hret n x hx (mem_Iio.mp hn).le).symm
    exact tendsto_nhds_unique hJ hconst
  intro x
  refine ⟨fun hx => ⟨hEq x hx,hmark x hx⟩,?_⟩
  rintro ⟨hj,hx⟩
  by_cases h : ∃ y : ℝ, ((t : ℝ),y) ∈ A
  · obtain ⟨y,hy⟩ := h
    have heq : x = y := hj.symm.trans (hEq y hy)
    simpa [heq] using hy
  · have h0 : J = fun _ => 0 := by
      funext n
      exact hzero n (fun y hy => False.elim (h ⟨y,hy⟩))
    have hj0 : j = 0 := tendsto_nhds_unique hJ (h0 ▸ tendsto_const_nhds)
    exact False.elim (hx (hj.symm.trans hj0))
