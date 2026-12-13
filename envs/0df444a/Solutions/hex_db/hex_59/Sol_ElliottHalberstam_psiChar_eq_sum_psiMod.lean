-- Prove2me | solution 1 for ElliottHalberstam.psiChar_eq_sum_psiMod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:02.345167+00:00
-- url     : https://prove2.me/submissions/0a8d026e-f9e6-4065-9372-d83d8f79dccb

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (χ : DirichletCharacter ℂ q) (x : ℝ) :
    psiChar x χ = ∑ a : (ZMod q)ˣ, χ a * (psiMod x q a : ℂ) := by
  have h1 : psiChar x χ = ∑ a : ZMod q, χ a * (psiMod x q a : ℂ) := by
    rw [psiChar, ← sum_fiberwise (Ioc (0 : ℕ) ⌊x⌋₊) (fun n : ℕ ↦ (n : ZMod q))]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [psiMod, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [(mem_filter.1 hn).2, mul_comm]
  rw [h1]
  refine (Fintype.sum_of_injective (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) Units.val_injective _ _
    (fun a ha ↦ ?_) fun _ ↦ rfl).symm
  have hnu : ¬ IsUnit a := fun hu ↦ ha ⟨hu.unit, rfl⟩
  rw [MulChar.map_nonunit χ hnu, zero_mul]
