-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.conditioning_ratio_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:19:13.332806+00:00
-- url     : https://prove2.me/submissions/8917c48e-1af3-4730-921a-4cc5c2a4d4ff

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V : Type} [DecidableEq V] (r : V) (N : Finset V) (f : Finset V → ℝ)
    (b : V → ℝ) (hb : ∀ v, 1 ≤ b v) (lam R : ℝ) (hlam : 0 < lam)
    -- N contains every nonroot side
    (hN : ∀ X : Finset V, r ∉ X → X ⊆ N)
    -- lam is the rooted minimum cut value
    (hopt : ∀ X : Finset V, r ∉ X → X.Nonempty → lam ≤ f X)
    -- R = max over nonempty rooted sides of lam b(X) / f(X)
    (hRub : ∀ X : Finset V, r ∉ X → X.Nonempty → lam * X.sum b / f X ≤ R)
    (hRatt : ∃ X : Finset V, r ∉ X ∧ X.Nonempty ∧ R = lam * X.sum b / f X) :
    -- an optimal sink side S forces R ≥ b(S)
    (∀ S : Finset V, r ∉ S → S.Nonempty → f S = lam → S.sum b ≤ R) ∧
    -- R ≥ 1 and R ≤ b(N) (so 1 ≤ R ≤ M when b(N) ≤ M)
    ((∃ S : Finset V, r ∉ S ∧ S.Nonempty ∧ f S = lam) → 1 ≤ R ∧ R ≤ N.sum b) := by
  have hsb : ∀ X : Finset V, X.Nonempty → 1 ≤ X.sum b := by
    intro X ⟨x, hx⟩
    have h0 : ∀ v ∈ X, 0 ≤ b v := fun v _ => le_trans zero_le_one (hb v)
    calc (1 : ℝ) ≤ b x := hb x
      _ ≤ X.sum b := single_le_sum h0 hx
  have part1 : ∀ S : Finset V, r ∉ S → S.Nonempty → f S = lam → S.sum b ≤ R := by
    intro S hr hne hf
    have := hRub S hr hne
    rw [hf, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (ne_of_gt hlam)] at this
    linarith [this]
  refine ⟨part1, fun ⟨S, hr, hne, hf⟩ => ⟨le_trans (hsb S hne) (part1 S hr hne hf), ?_⟩⟩
  obtain ⟨X, hrX, hneX, hR⟩ := hRatt
  have hfX : lam ≤ f X := hopt X hrX hneX
  have hfpos : 0 < f X := lt_of_lt_of_le hlam hfX
  have hbX : 0 ≤ X.sum b := le_trans zero_le_one (hsb X hneX)
  have hXN : X.sum b ≤ N.sum b :=
    sum_le_sum_of_subset_of_nonneg (hN X hrX) (fun v _ _ => le_trans zero_le_one (hb v))
  rw [hR, div_le_iff₀ hfpos]
  nlinarith
