-- Prove2me | Theorems.hex_27.hex_06.Thm_GlobalTheory_T_monge_ampere_density_change_of_variables
-- name    : GlobalTheory.T.monge_ampere_density_change_of_variables
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:08:30.940296+00:00
-- url     : https://prove2.me/theorems/27061836-ea66-547e-8d06-15cf75e7cff2
-- title:
--   T: monge ampere density change of variables
-- statement:
--   The T construction uses the monge ampere density change of variables property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityChangeOfVariablesStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityChangeOfVariablesStatement.lean#L11-L12

import Mathlib
import Definitions.hex_03.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariables
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_12.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariablesStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.monge_ampere_density_change_of_variables : ∀ (n : ℕ) (φ ψ : (Fin n → ℂ) → ℝ) (A : (Fin n → ℂ) → Fin n → ℂ) (G : (Fin n → ℂ) → ℂ) (t : Fin n → ℂ), AnalyticAt ℂ A t → AnalyticAt ℂ G t → ContDiffAt ℝ 2 φ (A t) → (∀ᶠ t' in 𝓝 t, ψ t' = φ (A t') + (G t').re) → maDensity (fun (_ : Fin n) => ψ) t = ‖LinearMap.det ((fderiv ℂ A t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))‖ ^ 2 * maDensity (fun (_ : Fin n) => φ) (A t) := by sorry
