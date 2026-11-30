-- Prove2me | Theorems.hex_3b.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_entry
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.logBound_entry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:23.020508+00:00
-- url     : https://prove2.me/theorems/3bb842fc-ba4d-5bc0-8e94-258f6ef1ed2b
-- title:
--   Cusp: log Bound entry
-- statement:
--   The Cusp construction uses the log Bound entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogBoundEventuallyBounds.lean#L126-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogBoundEventuallyBounds.lean#L126-L149

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_fa.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodMatrixLocalTrivialization
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PAnalyticDerivBound
import Definitions.hex_00.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PGramEntryDeriv
import Definitions.hex_f5.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PInvEntryBound
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder

theorem GlobalTheory.CompanionTheory.Ar.Cusp.logBound_entry {g m : ℕ} (u : Fin m → Fin g → ℂ) (H A W : Matrix (Fin g) (Fin g) ℂ)
    (hA : A.det ≠ 0) (hW : A * H * Aᴴ = W) (p q : Fin m) :
    u q ⬝ᵥ H *ᵥ star (u p) =
      (((Matrix.of u * A⁻¹)ᵀ)ᴴ * Wᵀ * (Matrix.of u * A⁻¹)ᵀ) p q := by sorry
