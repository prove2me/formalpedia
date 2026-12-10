-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.pderiv_mono_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:15:24.604562+00:00
-- url     : https://prove2.me/submissions/8a91f9ff-22b7-4b67-80c1-28340133ba9c

import Mathlib
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
variable {σ R : Type*} [CommRing R]
theorem solution (w : σ) (L : σ →₀ ℕ) (c : R) (h : L w = 0) : pderiv w (monomial L c) = 0 := by
  rw [pderiv_monomial]
  simp [h]
