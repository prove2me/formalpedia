-- Prove2me | Theorems.hex_05.hex_69.Thm_GlobalTheory_Harm_yForm_eq_sum
-- name    : GlobalTheory.Harm.yForm_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:02:30.793844+00:00
-- url     : https://prove2.me/theorems/05699aca-7c29-4272-b5e7-29845a6addb9
-- title:
--   Harm: y Form eq sum
-- statement:
--   The Harm construction uses the y Form eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L31-L33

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
omit [DecidableEq T]

theorem GlobalTheory.Harm.yForm_eq_sum (t : T) (b : Fin q) (φ : κ → R) :
    (yForm t b φ : Poly R T p q κ) = ∑ k, φ k • MvPolynomial.X (yVar t b k) := by sorry
