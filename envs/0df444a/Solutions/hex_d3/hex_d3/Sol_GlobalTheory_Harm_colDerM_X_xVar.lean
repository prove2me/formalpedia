-- Prove2me | solution 1 for GlobalTheory.Harm.colDerM_X_xVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:13:30.642708+00:00
-- url     : https://prove2.me/submissions/a4700e97-df07-4597-9b38-e14ce057eb39

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable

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
theorem _root_.solution (t t' : T) (X : Matrix κ κ R) (a : Fin p) (j : κ) :
    colDerM (q := q) t X (MvPolynomial.X (xVar t' a j)) = if t' = t then xForm t a (X j) else 0 := by
  simp [colDerM, mkDerivation_X]
end GlobalTheory.Harm
