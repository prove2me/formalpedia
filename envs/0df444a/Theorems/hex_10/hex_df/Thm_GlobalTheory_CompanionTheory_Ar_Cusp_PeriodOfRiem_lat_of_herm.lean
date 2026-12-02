-- Prove2me | Theorems.hex_10.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodOfRiem_lat_of_herm
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.lat_of_herm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:28:25.287152+00:00
-- url     : https://prove2.me/theorems/10dfa919-067a-5c64-a36b-765e2cfd6da0
-- title:
--   Period Of Riem: lat of herm
-- statement:
--   The Period Of Riem construction uses the lat of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean#L29-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean#L29-L78

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicPeriodFamily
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
variable {g : ℕ} {Λ : Type} [AddCommGroup Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.lat_of_herm [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hr : Module.finrank ℤ Λ = 2 * g)
    (form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (hu : Function.Bijective form) (Q : Λ →+ (Fin g → ℂ))
    (Hm : Matrix (Fin g) (Fin g) ℂ)
    (him : ∀ x y, (hermForm Hm (Q x) (Q y)).im = (form x y : ℝ)) :
    Function.Injective Q ∧ DiscreteTopology Q.range ∧ Submodule.span ℝ (Set.range Q) = ⊤ := by sorry
