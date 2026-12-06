-- Prove2me | Theorems.hex_3f.hex_5f.Thm_GlobalTheory_JSW_KerDeriv_norm_chart_le
-- name    : GlobalTheory.JSW.KerDeriv.norm_chart_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:20.544411+00:00
-- url     : https://prove2.me/theorems/3f5f3f8c-839a-5bac-a784-9b3bd0076fb7
-- title:
--   Ker Deriv: norm chart le
-- statement:
--   The Ker Deriv construction uses the norm chart le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasFDerivAtRealLieChartKernelOperatorAtOne.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasFDerivAtRealLieChartKernelOperatorAtOne.lean#L44-L49

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_ef.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormFderivChartLeOfBoundedLieDerivativesStatement
import Definitions.hex_8d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealLieChartKernelOperatorAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW Topology
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KerDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.KerDeriv.norm_chart_le (φ : GA E a → ℂ) (g : GA E a) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (Y : Lie E a) :
    ‖chart φ g Y‖ ≤ max C 0 := by sorry
