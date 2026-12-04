-- Prove2me | Theorems.hex_1f.hex_26.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_PrimFormula_partial_tendsto
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula.partial_tendsto
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:56:58.678991+00:00
-- url     : https://prove2.me/theorems/1f26cd14-18dd-51b7-ba6d-5ca27b2754b2
-- title:
--   Prim Formula: partial tendsto
-- statement:
--   The Prim Formula construction uses the partial tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupMulISupMono.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupMulISupMono.lean#L71-L85

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_4a.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductLintegralLimitStatement
import Definitions.hex_88.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurableStatement
import Definitions.hex_d6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupFiniteProductTailLimit
import Definitions.hex_56.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZero
import Definitions.hex_c7.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupMulISupMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula.partial_tendsto {ι : Type} [DecidableEq ι] (x : ι → ℝ) (S : Finset ι)
    (hx : Summable (fun v => |x v - 1|)) :
    Tendsto (fun S' : Finset ι => ∏ v ∈ (S ∪ S') \ S, x v) atTop
      (𝓝 (∏' v : {v // v ∉ S}, x v.1)) := by sorry
