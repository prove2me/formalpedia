-- Prove2me | Theorems.hex_0e.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PoleDisc_disc_of_pole
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.PoleDisc.disc_of_pole
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:26:15.515592+00:00
-- url     : https://prove2.me/theorems/0ecd9459-295c-5951-8083-1478ec466609
-- title:
--   Pole Disc: disc of pole
-- statement:
--   The Pole Disc construction uses the disc of pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicDiscRatioGrowth.lean#L110-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicDiscRatioGrowth.lean#L110-L150

import Mathlib
import Definitions.hex_b4.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrPointAnalyticDiscStatement
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointComponentLocalRing
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_9e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAlgebraMapOfIntegralAtHeightOnePrimesStatement
import Definitions.hex_8a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeigStatement
import Definitions.hex_1c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscRatioGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PoleDisc
open GlobalTheory.CompanionTheory.Ar.CptModel

theorem GlobalTheory.CompanionTheory.Ar.Flat.PoleDisc.disc_of_pole {R K : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K]
    [Algebra ℚ R] [Algebra.FiniteType ℚ R] [Algebra R K] [IsFractionRing R K] (g h b : R)
    (hh : algebraMap R K h ≠ 0) (hb : algebraMap R K b ≠ 0)
    (ht : ∀ a : R, algebraMap R K a ≠ algebraMap R K g / algebraMap R K h) :
    ∃ (ψ : ℂ → (R →+* ℂ)) (C : ℝ), (∀ a : R, DifferentiableOn ℂ (fun z => ψ z a) (Metric.ball 0 1)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ψ z b ≠ 0 ∧ ψ z h ≠ 0 ∧ ‖ψ z h‖ ≤ C * ‖z‖ * ‖ψ z g‖ := by sorry
