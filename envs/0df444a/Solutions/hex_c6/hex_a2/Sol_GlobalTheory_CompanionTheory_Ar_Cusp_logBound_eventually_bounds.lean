-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.logBound_eventually_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:08:14.00864+00:00
-- url     : https://prove2.me/submissions/6c01c653-cfa5-460a-80cd-f506d08c4974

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
import Theorems.hex_33.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_smul_one_le
import Theorems.hex_f2.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_continuousAt_matrix_inv
import Theorems.hex_0a.hex_32.Thm_GlobalTheory_inv_smul_one_le_inv_of_le_smul_one
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_le_re_trace_smul_one_of_posSemidef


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
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {X : Type*} [TopologicalSpace X] {k : ℕ}
    (T : X → Matrix (Fin k) (Fin k) ℂ) (x : X) (hT : ContinuousAt T x) (hx : (T x).PosDef)
    (hp : ∀ᶠ y in 𝓝 x, (T y).PosSemidef) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ y in 𝓝 x, δ • (1 : Matrix (Fin k) (Fin k) ℂ) ≤ T y ∧
      T y ≤ K • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  have hdet0 : (T x).det ≠ 0 := hx.det_pos.ne'
  have hinv := GlobalTheory.CompanionTheory.Ar.Flat.continuousAt_matrix_inv T x hT hdet0
  have hdet : ContinuousAt (fun y => (T y).det) x :=
    (continuous_id.matrix_det).continuousAt.comp hT
  have htr : Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => (M.trace).re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have h1 : ContinuousAt (fun y => ((T y).trace).re) x := htr.continuousAt.comp hT
  have h2 : ContinuousAt (fun y => (((T y)⁻¹).trace).re) x := htr.continuousAt.comp hinv
  obtain ⟨K, hK⟩ : ∃ K, K = max 1 (((T x).trace).re + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = max 1 ((((T x)⁻¹).trace).re + 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ lt_max_of_lt_left one_pos
  have hB0 : 0 < B := hB ▸ lt_max_of_lt_left one_pos
  have e1 : ∀ᶠ y in 𝓝 x, ((T y).trace).re < K :=
    h1.eventually_lt continuousAt_const (hK ▸ lt_max_of_lt_right (lt_add_one _))
  have e2 : ∀ᶠ y in 𝓝 x, (((T y)⁻¹).trace).re < B :=
    h2.eventually_lt continuousAt_const (hB ▸ lt_max_of_lt_right (lt_add_one _))
  refine ⟨B⁻¹, K, inv_pos.2 hB0, hK0, ?_⟩
  filter_upwards [hp, hdet.eventually_ne hdet0, e1, e2] with y hy hd y1 y2
  have hu : IsUnit (T y) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
  have hPD : (T y).PosDef := hy.posDef_iff_isUnit.2 hu
  have hl : T y ≤ ((T y).trace).re • (1 : Matrix (Fin k) (Fin k) ℂ) :=
    GlobalTheory.le_re_trace_smul_one_of_posSemidef hy
  have hl2 : (T y)⁻¹ ≤ (((T y)⁻¹).trace).re • (1 : Matrix (Fin k) (Fin k) ℂ) :=
    GlobalTheory.le_re_trace_smul_one_of_posSemidef hPD.inv.posSemidef
  refine ⟨?_, hl.trans (logBound_smul_one_le y1.le)⟩
  have hh := GlobalTheory.inv_smul_one_le_inv_of_le_smul_one hPD.inv hB0
    (hl2.trans (logBound_smul_one_le y2.le))
  rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)] at hh
end GlobalTheory.CompanionTheory.Ar.Cusp
