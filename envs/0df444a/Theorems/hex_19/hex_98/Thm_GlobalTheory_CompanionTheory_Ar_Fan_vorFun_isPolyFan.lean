-- Prove2me | Theorems.hex_19.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Fan_vorFun_isPolyFan
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.vorFun_isPolyFan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:44.852041+00:00
-- url     : https://prove2.me/theorems/199813dd-a085-52ac-98b6-4b060c976bf6
-- title:
--   Fan: vor Fun is Poly Fan
-- statement:
--   The Fan construction uses the vor Fun is Poly Fan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/VoronoiFanIsPolyhedral.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/VoronoiFanIsPolyhedral.lean#L13-L24

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_ec.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VorFunHomogSuperadd
import Definitions.hex_de.hex_38.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeFinitelyManyOrbitsStatement
import Definitions.hex_d5.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFunctionIntegralPositiveStatement
import Definitions.hex_4d.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.CompanionTheory.Ar.Fan.vorFun_isPolyFan : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (g q : ℕ),
    (∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [Module.Projective O Y], HasRedCover bar Y) →
    Module.finrank ℤ O * q ≤ g → IsPolyFan bar q (vorFun O g) := by sorry
