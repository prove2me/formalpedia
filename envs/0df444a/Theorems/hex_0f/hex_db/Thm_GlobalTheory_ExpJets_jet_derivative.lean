-- Prove2me | Theorems.hex_0f.hex_db.Thm_GlobalTheory_ExpJets_jet_derivative
-- name    : GlobalTheory.ExpJets.jet_derivative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:10:50.757835+00:00
-- url     : https://prove2.me/theorems/0fdb6075-f18c-5b1e-b255-df889c2fe3a0
-- title:
--   Exp Jets: jet derivative
-- statement:
--   The Exp Jets construction uses the jet derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormJetExpNegMulLe.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormJetExpNegMulLe.lean#L54-L59

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ExpJets
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ExpJets.jet_derivative (A : PowerSeries ℂ_[p]) (n : ℕ) :
    (n.factorial : ℂ_[p]) * coeff n (d⁄dX ℂ_[p] A) =
      ((n + 1).factorial : ℂ_[p]) * coeff (n + 1) A := by sorry
