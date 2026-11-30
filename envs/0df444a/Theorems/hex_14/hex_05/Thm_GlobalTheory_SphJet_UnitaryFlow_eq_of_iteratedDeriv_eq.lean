-- Prove2me | Theorems.hex_14.hex_05.Thm_GlobalTheory_SphJet_UnitaryFlow_eq_of_iteratedDeriv_eq
-- name    : GlobalTheory.SphJet.UnitaryFlow.eq_of_iteratedDeriv_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:05:43.820197+00:00
-- url     : https://prove2.me/theorems/1405cb39-96c6-55f0-9091-8693d0512b18
-- title:
--   Unitary Flow: eq of iterated Deriv eq
-- statement:
--   The Unitary Flow construction uses the eq of iterated Deriv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L69-L88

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

theorem GlobalTheory.SphJet.UnitaryFlow.eq_of_iteratedDeriv_eq (f g : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hg : AnalyticOnNhd ℝ g Set.univ) (h : ∀ m, iteratedDeriv m f 0 = iteratedDeriv m g 0)
    (t : ℝ) : f t = g t := by sorry
