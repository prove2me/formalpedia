-- Prove2me | Theorems.hex_25.hex_38.Thm_GlobalTheory_BundleIsoMetric_div_normSq_isMetric_chernIsFlat
-- name    : GlobalTheory.BundleIsoMetric.div_normSq_isMetric_chernIsFlat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:21:35.296145+00:00
-- url     : https://prove2.me/theorems/2538c90f-4c79-488e-a130-460535b9dcbc
-- title:
--   Bundle Iso Metric: div norm Sq is Metric chern Is Flat
-- statement:
--   The Bundle Iso Metric construction uses the div norm Sq is Metric chern Is Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricBundleIsomorphismFlat.lean#L47-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricBundleIsomorphismFlat.lean#L47-L81

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoMetric

theorem GlobalTheory.BundleIsoMetric.div_normSq_isMetric_chernIsFlat : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap B τ → ∀ (M : Submodule ℤ (Fl g)) (j j' : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ)
    (φ : Pt E g → ℂ), IsMetric B τ M j h → ChernIsFlat B τ h → IsBundleIso B τ M j j' φ →
    IsMetric B τ M j' (fun P => h P / ‖φ P‖ ^ 2) ∧
      ChernIsFlat B τ (fun P => h P / ‖φ P‖ ^ 2) := by sorry
