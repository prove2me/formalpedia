-- Prove2me | Theorems.hex_33.hex_c0.Thm_GlobalTheory_CentreSmooth_chart_smoothing
-- name    : GlobalTheory.CentreSmooth.chart_smoothing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:09:41.692553+00:00
-- url     : https://prove2.me/theorems/33c02d53-57ae-5ef3-9467-91170db92d5b
-- title:
--   Centre Smooth: chart smoothing
-- statement:
--   The Centre Smooth construction uses the chart smoothing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L243-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L243-L251

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CentreSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CentreSmooth.chart_smoothing (ν : Measure (Lie E a)) (α : Lie E a → ℂ) (φ : Sm E a) (g : GA E a) :
    chart (smoothing ν α φ.1) g = fun x => ∫ y, α y * (transFam φ g y).1 x ∂ν := by sorry
