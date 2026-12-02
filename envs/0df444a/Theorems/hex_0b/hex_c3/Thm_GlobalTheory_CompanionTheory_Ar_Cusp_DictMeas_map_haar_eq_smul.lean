-- Prove2me | Theorems.hex_0b.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_map_haar_eq_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas.map_haar_eq_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:15:23.289144+00:00
-- url     : https://prove2.me/theorems/0bc3ba66-c0c1-5779-867f-fcd78da6cbb0
-- title:
--   Dict Meas: map haar eq smul
-- statement:
--   The Dict Meas construction uses the map haar eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HaarPushforwardEqBallDensity.lean#L149-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HaarPushforwardEqBallDensity.lean#L149-L252

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_36.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantStabCompact
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8a.hex_13.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotentialStatement
import Definitions.hex_12.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariablesStatement
import Definitions.hex_be.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HaarPushforwardEqBallDensity
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
open scoped Pointwise NNReal
open Measure
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas.map_haar_eq_smul {π : G → X} (hc : Continuous π) (hs : Function.Surjective π) {T : G → X → X}
    (hT : ∀ a, Continuous (T a)) (hπ : ∀ a b, π (a * b) = T a (π b)) {K : Set G} (hK : IsCompact K)
    (hf : ∀ a b, π a = π b → a⁻¹ * b ∈ K) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] (hν : ∀ a, ν.map (T a) = ν) (h0 : ν ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.map π = c • ν := by sorry
