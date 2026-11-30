-- Prove2me | Theorems.hex_33.hex_4b.Thm_GlobalTheory_CompanionTheory_NewtonStep_mul_eval_eq
-- name    : GlobalTheory.CompanionTheory.NewtonStep.mul_eval_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:38.67915+00:00
-- url     : https://prove2.me/theorems/334bb19d-6a35-5d41-946d-dab7b0e8813a
-- title:
--   Newton Step: mul eval eq
-- statement:
--   The Newton Step construction uses the mul eval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationLocalToGlobal.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationLocalToGlobal.lean#L11-L14

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalInductionStatement
import Definitions.hex_53.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIffStatement
import Definitions.hex_ef.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewtonStep
variable {S : Type} [CommRing S]

theorem GlobalTheory.CompanionTheory.NewtonStep.mul_eval_eq (Q : Polynomial S) {e z w : S} (h : e * (z - w) = 0) :
    e * Q.eval z = e * Q.eval w := by sorry
