-- Prove2me | solution 1 for GlobalTheory.EtRoot.not_X_dvd_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:38:42.116535+00:00
-- url     : https://prove2.me/submissions/dd0ce77a-8c70-402a-84c5-1220c36759e7

import Mathlib
set_option autoImplicit false
open MvPolynomial
theorem solution {K : Type} [Field K] {n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    ¬ (X i : MvPolynomial (Fin n) K) ∣ X k := by
  intro h
  obtain ⟨q, hq⟩ := h
  have h1 := congrArg (fun p => MvPolynomial.eval (fun j => if j = i then (0:K) else 1) p) hq
  simp [Ne.symm hik] at h1
