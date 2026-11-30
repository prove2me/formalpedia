-- Prove2me | solution 1 for GlobalTheory.Harm.colDerM_xForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:51:14.56521+00:00
-- url     : https://prove2.me/submissions/abf9c560-6158-4889-baa8-93954d5fad65

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_Harm_colDerM_X_xVar
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_Harm_xForm_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t t' : T) (X : Matrix κ κ R) (a : Fin p) (ε : κ → R) :
    colDerM (q := q) t X (xForm t' a ε) = if t' = t then xForm t a (ε ᵥ* X) else 0 := by
  have hv : ε ᵥ* X = ∑ k, ε k • X k := by ext l; simp [vecMul, dotProduct]
  rw [xForm_eq_sum, map_sum]
  simp only [Derivation.map_smul, colDerM_X_xVar]
  split_ifs with h
  · rw [hv, map_sum]; simp [map_smul]
  · simp
end GlobalTheory.Harm
