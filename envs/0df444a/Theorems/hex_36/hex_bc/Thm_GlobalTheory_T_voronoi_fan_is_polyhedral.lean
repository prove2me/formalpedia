-- Prove2me | Theorems.hex_36.hex_bc.Thm_GlobalTheory_T_voronoi_fan_is_polyhedral
-- name    : GlobalTheory.T.voronoi_fan_is_polyhedral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:31:52.654875+00:00
-- url     : https://prove2.me/theorems/36bc5098-060c-5814-937b-5714e9dd23f5
-- title:
--   T: voronoi fan is polyhedral
-- statement:
--   The T construction uses the voronoi fan is polyhedral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/VoronoiFanIsPolyhedralStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/VoronoiFanIsPolyhedralStatement.lean#L5-L6

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_4d.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedral
import Definitions.hex_34.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.T.voronoi_fan_is_polyhedral : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (g q : ℕ), (∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [Module.Projective O Y], HasRedCover bar Y) → Module.finrank ℤ O * q ≤ g → IsPolyFan bar q (vorFun O g) := by sorry
