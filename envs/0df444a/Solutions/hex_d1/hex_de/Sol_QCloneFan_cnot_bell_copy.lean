-- Prove2me | solution 1 for QCloneFan.cnot_bell_copy
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:31.751355+00:00
-- url     : https://prove2.me/submissions/36e042c9-52f3-456a-8f12-2e3741c53022

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

open QCloneFan Matrix

theorem solution :
    let Φp := bell 2 0 0
    let Ψp := bell 2 1 0
    localCnot 2 *ᵥ (fun p => Ψp p.1 * Φp p.2) = (fun p => Ψp p.1 * Ψp p.2) ∧
    localCnot 2 *ᵥ (fun p => Φp p.1 * Φp p.2) = (fun p => Φp p.1 * Φp p.2) := by
  have act (v : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ) (a b c d : Fin 2) :
      (localCnot 2 *ᵥ v) ((a, b), (c, d)) = v ((a, b), (c - a, d - b)) := by
    rw [mulVec, dotProduct, Finset.sum_eq_single_of_mem ((a, b), (c - a, d - b))
      (Finset.mem_univ _)]
    · simp [localCnot]
    · rintro ⟨⟨x, y⟩, u, w⟩ _ hne
      rw [localCnot, of_apply, if_neg, zero_mul]
      rintro ⟨h, rfl, rfl⟩
      cases h
      exact hne (by simp)
  have copy (m : Fin 2) :
      localCnot 2 *ᵥ (fun p => bell 2 m 0 p.1 * bell 2 0 0 p.2) =
        (fun p => bell 2 m 0 p.1 * bell 2 m 0 p.2) := by
    funext ⟨⟨a, b⟩, c, d⟩
    rw [act]
    by_cases h : b = a + m
    · have hs : d - b = c - a ↔ d = c + m := by
        rw [sub_eq_iff_eq_add, h, ← add_assoc, sub_add_cancel]
      simp [bell, hs]
    · simp [bell, h]
  exact ⟨copy 1, copy 0⟩
