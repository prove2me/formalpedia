-- Prove2me | Theorems.hex_0e.hex_2c.Thm_GlobalTheory_SphJet_UnitaryFlow_factorial_two_mul_le
-- name    : GlobalTheory.SphJet.UnitaryFlow.factorial_two_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:05:45.054818+00:00
-- url     : https://prove2.me/theorems/0e2c6443-2f03-5e2e-bae6-a5b7d7bad8be
-- title:
--   Unitary Flow: factorial two mul le
-- statement:
--   The Unitary Flow construction uses the factorial two mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L48-L57

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFlowCoeffEqOfTaylorSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.UnitaryFlow
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.SphJet.UnitaryFlow.factorial_two_mul_le (m : ℕ) :
    (((2 * m).factorial : ℕ) : ℝ) ≤ 2 ^ (2 * m) * (m.factorial : ℝ) ^ 2 := by sorry
