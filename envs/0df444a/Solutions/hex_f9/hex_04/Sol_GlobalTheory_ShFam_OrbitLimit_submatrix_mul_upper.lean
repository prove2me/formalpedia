-- Prove2me | solution 1 for GlobalTheory.ShFam.OrbitLimit.submatrix_mul_upper
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:05:44.5487+00:00
-- url     : https://prove2.me/submissions/4e33ff14-eed9-4729-808d-0181359f23cb

import Mathlib

open Filter Topology Matrix
open scoped ComplexOrder
noncomputable section

theorem solution {N p : ℕ} (hp : p ≤ N) (y b : Matrix (Fin N) (Fin N) ℂ)
    (hb : ∀ a c, c < a → b a c = 0) :
    (y * b).submatrix id (Fin.castLE hp) =
      y.submatrix id (Fin.castLE hp) * b.submatrix (Fin.castLE hp) (Fin.castLE hp) := by
  ext i j
  simp only [submatrix_apply, id, mul_apply]
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => Fin.castLE hp k) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ h => Fin.castLE_injective hp h) ?_ (fun _ _ _ => rfl)
  intro k _ hk
  have hkj : k ≤ Fin.castLE hp j := by
    by_contra h
    exact hk (by rw [hb _ _ (lt_of_not_ge h), mul_zero])
  refine ⟨⟨k, lt_of_le_of_lt hkj (by simp)⟩, Finset.mem_univ _, ?_, rfl⟩
  have : (Fin.castLE hp ⟨k, lt_of_le_of_lt hkj (by simp)⟩ : Fin N) = k := rfl
  rwa [this]
