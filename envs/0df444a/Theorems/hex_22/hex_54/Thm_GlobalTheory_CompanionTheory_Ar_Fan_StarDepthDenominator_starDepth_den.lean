-- Prove2me | Theorems.hex_22.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarDepthDenominator_starDepth_den
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.StarDepthDenominator.starDepth_den
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:02:43.167397+00:00
-- url     : https://prove2.me/theorems/2254eee6-4e65-5b29-a7bf-5a910396ae69
-- title:
--   Star Depth Denominator: star Depth den
-- statement:
--   The Star Depth Denominator construction uses the star Depth den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarDepthBoundedDenominator.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarDepthBoundedDenominator.lean#L11-L33

import Mathlib
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthCommonDenominatorRankLe
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedNonnegFormInPsdConeStatement
import Definitions.hex_ea.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthBoundedDenominator
import Theorems.hex_af.hex_b3.Thm_GlobalTheory_PolFan_StarDen_starDepth_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.StarDepthDenominator

theorem GlobalTheory.CompanionTheory.Ar.Fan.StarDepthDenominator.starDepth_den : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O),
    CMOrd O bar → ∀ (q : ℕ) (ψ w : InvFun O), IsPolyFan bar q ψ → IsCentreSet bar q ψ w → ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q →
        ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → ∃ n : ℤ, (D₀ : ℝ) * (starDepth bar ψ w).evalZ β = n := by sorry
