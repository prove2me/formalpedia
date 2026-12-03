-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.pderiv_keep
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:08.588587+00:00
-- url     : https://prove2.me/submissions/c50eef8c-a72d-4c74-8ea6-5dda97deb976

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime]

theorem solution {σ : Type} (v : σ) (Q Q' : Set (σ →₀ ℕ))
    (h : ∀ m ∈ Q, 1 ≤ m v → m - Finsupp.single v 1 ∈ Q') :
    ∀ x ∈ restrictSupport ℚ_[p] Q, pderiv v x ∈ restrictSupport ℚ_[p] Q' := by
  classical
  intro x hx
  have hx' := (mem_restrictSupport_iff ℚ_[p]).mp hx
  rw [x.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [pderiv_monomial]
  by_cases hmv : m v = 0
  · simp [hmv]
  · rw [mem_restrictSupport_iff]
    intro m' hm'
    have h1 := support_monomial_subset hm'
    rw [Finset.mem_singleton] at h1
    rw [h1]
    exact h m (hx' hm) (Nat.one_le_iff_ne_zero.mpr hmv)
