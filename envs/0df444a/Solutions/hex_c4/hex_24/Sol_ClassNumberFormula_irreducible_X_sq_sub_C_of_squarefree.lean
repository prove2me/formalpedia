-- Prove2me | solution 1 for ClassNumberFormula.irreducible_X_sq_sub_C_of_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:37:27.420054+00:00
-- url     : https://prove2.me/submissions/811da759-c714-4650-8843-177d84955782

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0)
    (hm1 : m ≠ 1) : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have hsq : IsSquare (m : ℚ) := ⟨b, by rw [← hb]; ring⟩
  rw [Rat.isSquare_intCast_iff] at hsq
  obtain ⟨k, hk⟩ := hsq
  have hu : IsUnit k := hm k (by rw [hk])
  rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at hk <;> exact hm1 hk
