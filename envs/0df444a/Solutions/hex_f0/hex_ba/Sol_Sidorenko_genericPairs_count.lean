-- Prove2me | solution 1 for Sidorenko.genericPairs_count
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-12T13:51:56.398771+00:00
-- url     : https://prove2.me/submissions/e4f93886-b04f-4e46-a458-c4b42a6610b0

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Definitions.hex_ec.hex_04.Def_SidorenkoGenericBasis
set_option autoImplicit false

open Classical in
open Sidorenko Module in
theorem solution {K H : Type*} [Field K] [Fintype K] [AddCommGroup H] [Module K H] [Fintype H] [FiniteDimensional K H] (hH : finrank K H = 2) (s t u : Submodule K H) :
    (Fintype.card K ^ 2 - 4 * Fintype.card K) * (Fintype.card K ^ 2 - Fintype.card K) ≤
      ((genericFirst s t u).sigma fun x => Finset.univ \ subspacePoints (K ∙ x)).card := by
  classical
  rw [Finset.card_sigma]
  calc
    _ ≤ (genericFirst s t u).card * (Fintype.card K ^ 2 - Fintype.card K) :=
      Nat.mul_le_mul_right _ (genericFirst_card hH s t u)
    _ = ∑ x ∈ genericFirst s t u, (Fintype.card K ^ 2 - Fintype.card K) := by
      rw [Finset.sum_const_nat]
      simp
    _ = ∑ x ∈ genericFirst s t u, (Finset.univ \ subspacePoints (K ∙ x)).card := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (genericSecond_card hH ((mem_genericFirst s t u x).mp hx).1).symm

