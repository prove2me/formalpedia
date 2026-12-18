-- Prove2me | Theorems.hex_29.hex_c1.Thm_GlobalTheory_T_contact_set_spanned_of_cover
-- name    : GlobalTheory.T.contact_set_spanned_of_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:45:03.562259+00:00
-- url     : https://prove2.me/theorems/29c1dcdb-0451-5ae6-b9e7-7c0e38eb6f4d
-- title:
--   T: contact set spanned of cover
-- statement:
--   The T construction uses the contact set spanned of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ContactSetSpannedOfCoverStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ContactSetSpannedOfCoverStatement.lean#L5-L6

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_8c.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ContactSetSpannedOfCover
import Definitions.hex_f5.hex_28.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ContactSetSpannedOfCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.T.contact_set_spanned_of_cover : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), (∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [Module.Projective O Y], HasRedCover bar Y) → ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X] (ι : Type) [Finite ι] (a : ι → X), Covers2 a → IsSpanned bar (contact bar a) := by sorry
