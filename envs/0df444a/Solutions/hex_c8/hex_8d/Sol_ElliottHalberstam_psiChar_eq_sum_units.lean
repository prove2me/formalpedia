-- Prove2me | solution 1 for ElliottHalberstam.psiChar_eq_sum_units
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:26.042179+00:00
-- url     : https://prove2.me/submissions/6578bb80-0094-49f3-8c8c-4bffdda1111e

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion
import Theorems.hex_db.hex_59.Thm_ElliottHalberstam_psiChar_eq_sum_psiMod

open Finset ArithmeticFunction
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (x : ℝ) :
    psiChar x χ = ∑ a : (ZMod q)ˣ,
      χ a * ((psiMod x q a - Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ) := by
  have h0 : ∑ a : (ZMod q)ˣ, χ (a : ZMod q) = 0 := by
    have h := MulChar.sum_eq_zero_of_ne_one hχ
    rw [← h]
    refine Fintype.sum_of_injective (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) Units.val_injective _ _
      (fun a ha ↦ ?_) fun _ ↦ rfl
    exact MulChar.map_nonunit χ fun hu ↦ ha ⟨hu.unit, rfl⟩
  rw [psiChar_eq_sum_psiMod]
  have : ∀ a : (ZMod q)ˣ, χ a * ((psiMod x q a - Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ) =
      χ a * (psiMod x q a : ℂ) - χ a * ((Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ) := fun a ↦ by
    push_cast; ring
  simp_rw [this]
  rw [sum_sub_distrib, ← sum_mul, h0, zero_mul, sub_zero]
