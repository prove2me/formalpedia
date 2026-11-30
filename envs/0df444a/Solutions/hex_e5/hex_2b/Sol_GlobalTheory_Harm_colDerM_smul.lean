-- Prove2me | solution 1 for GlobalTheory.Harm.colDerM_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:29:33.561703+00:00
-- url     : https://prove2.me/submissions/f9127ba0-489b-4577-b995-e8958badc29f

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_Harm_colDerM_X_xVar
import Theorems.hex_4a.hex_34.Thm_GlobalTheory_Harm_colDerM_X_yVar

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
  [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (c : R) (X : Matrix κ κ R) :
    colDerM (p := p) (q := q) t (c • X) = c • colDerM t X := by
  refine MvPolynomial.derivation_ext fun ⟨t', r, j⟩ => ?_
  rcases r with a | b
  · rw [Derivation.smul_apply, colDerM_X_xVar, colDerM_X_xVar]
    split_ifs
    · have : (c • X) j = c • X j := rfl
      rw [this, map_smul]
    · simp
  · rw [Derivation.smul_apply, colDerM_X_yVar, colDerM_X_yVar]
    split_ifs
    · have : (fun r => (c • X) r j) = c • (fun r => X r j) := rfl
      rw [this, map_smul, smul_neg]
    · simp
end GlobalTheory.Harm
