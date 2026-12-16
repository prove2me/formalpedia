-- Prove2me | Theorems.hex_47.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Fan_TwistedOrbitCentres_isTwG_orbFun
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.TwistedOrbitCentres.isTwG_orbFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:15:11.375481+00:00
-- url     : https://prove2.me/theorems/47605aec-f86b-5a01-840a-a350dc1e5ff9
-- title:
--   Twisted Orbit Centres: is Tw G orb Fun
-- statement:
--   The Twisted Orbit Centres construction uses the is Tw G orb Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsTwistedCentreSet.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsTwistedCentreSet.lean#L15-L29

import Mathlib
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantOrbitCentreMarkingPolyFan
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_9b.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_EqOfOrbitMarkInCellConeStatement
import Definitions.hex_3a.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_OrbitMarkCoordinateLtOneStatement
import Definitions.hex_0e.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsTwistedCentreSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.TwistedOrbitCentres

theorem GlobalTheory.CompanionTheory.Ar.Fan.TwistedOrbitCentres.isTwG_orbFun {O : Type} [CommRing O] {X₀ : Type} [AddCommGroup X₀] [Module O X₀] (w0 : O)
    (v : LinearMap.BilinForm ℤ X₀) : IsTwG w0 (OrbMark.orbFun O w0 v) := by sorry
