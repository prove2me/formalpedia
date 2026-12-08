-- Prove2me | Theorems.hex_0c.hex_59.Thm_GlobalTheory_CentreSmooth_fderiv_integral_mul
-- name    : GlobalTheory.CentreSmooth.fderiv_integral_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:10:04.2938+00:00
-- url     : https://prove2.me/theorems/0c59e550-c6b8-5df0-8420-04aa13a7aa39
-- title:
--   Centre Smooth: fderiv integral mul
-- statement:
--   The Centre Smooth construction uses the fderiv integral mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L33-L37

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set V}
variable [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.CentreSmooth.fderiv_integral_mul (ν : Measure V) [ν.IsAddHaarMeasure] (hU : IsOpen U) {α : V → ℂ}
    (hα : IsTest U α) {K : V × V → ℂ} (hK : ContDiffOn ℝ ∞ K (U ×ˢ U)) {x : V} (hx : x ∈ U) (v : V) :
    fderiv ℝ (fun x' => ∫ y, α y * K (x', y) ∂ν) x v =
      ∫ y, α y * fderiv ℝ (fun x' => K (x', y)) x v ∂ν := by sorry
