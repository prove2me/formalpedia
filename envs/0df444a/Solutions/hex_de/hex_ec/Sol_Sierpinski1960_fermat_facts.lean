-- Prove2me | solution 1 for Sierpinski1960.fermat_facts
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:15:17.658543+00:00
-- url     : https://prove2.me/submissions/765601db-84ae-429e-8c4e-b4b90b71e7b4

import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

import Mathlib.FieldTheory.Finite.Basic

open Nat

namespace Sierp1960Work

theorem cofactor_eq : fermatNumber 5 / 641 = 6700417 := by norm_num [fermatNumber]

end Sierp1960Work

open Sierp1960Work

theorem solution :
    (∀ m : ℕ, m ≤ 4 → (fermatNumber m).Prime) ∧
    (641 : ℕ).Prime ∧ (fermatNumber 5 / 641).Prime ∧
    641 * (fermatNumber 5 / 641) = fermatNumber 5 ∧
    fermatNumber 4 < fermatNumber 5 / 641 := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · intro m hm
    interval_cases m <;> norm_num [fermatNumber]
  · rw [cofactor_eq]; norm_num
  · rw [cofactor_eq]; norm_num [fermatNumber]
  · rw [cofactor_eq]; norm_num [fermatNumber]
