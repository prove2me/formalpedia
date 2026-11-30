-- Prove2me | Theorems.hex_18.hex_be.Thm_GlobalTheory_SphJet_UnitaryFlow_iteratedDeriv_chain
-- name    : GlobalTheory.SphJet.UnitaryFlow.iteratedDeriv_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:05:45.262231+00:00
-- url     : https://prove2.me/theorems/18be2be5-03a2-5292-b0f2-7672cea19242
-- title:
--   Unitary Flow: iterated Deriv chain
-- statement:
--   The Unitary Flow construction uses the iterated Deriv chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L59-L67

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

theorem GlobalTheory.SphJet.UnitaryFlow.iteratedDeriv_chain (g : ℕ → ℝ → ℂ)
    (hg : ∀ m t, HasDerivAt (g m) (g (m + 1) t) t) (m : ℕ) :
    iteratedDeriv m (g 0) = g m := by sorry
