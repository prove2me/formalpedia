-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.signVariations_lt_card_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:03.982813+00:00
-- url     : https://prove2.me/submissions/33a405b3-cd80-47a4-ab9d-e1b06df5e1fa

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {P : ℝ[X]} (hP : P ≠ 0) :
    P.signVariations < P.support.card := by
  induction hs : P.support.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
      by_cases hE : P.eraseLead = 0
      · have hcard : P.support.card = 1 :=
          Polynomial.card_support_eq_one_of_eraseLead_eq_zero hP hE
        have hn : n = 1 := by omega
        subst n
        rw [← Polynomial.eraseLead_add_C_mul_X_pow P, hE, zero_add,
          Polynomial.C_mul_X_pow_eq_monomial]
        simp [hP]
      · have hlt : P.eraseLead.support.card < n := by
          rw [← hs]
          exact Polynomial.eraseLead_support_card_lt hP
        calc
          P.signVariations ≤ P.eraseLead.signVariations + 1 :=
            Polynomial.signVariations_le_eraseLead_succ P
          _ < P.eraseLead.support.card + 1 :=
            Nat.add_lt_add_right (ih _ hlt hE rfl) 1
          _ = P.support.card := Polynomial.card_support_eraseLead_add_one hP
          _ = n := hs
end ColomboGeneralK2.OddSeparatedPowers
