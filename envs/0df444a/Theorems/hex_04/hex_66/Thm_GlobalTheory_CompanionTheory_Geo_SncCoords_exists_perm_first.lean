-- Prove2me | Theorems.hex_04.hex_66.Thm_GlobalTheory_CompanionTheory_Geo_SncCoords_exists_perm_first
-- name    : GlobalTheory.CompanionTheory.Geo.SncCoords.exists_perm_first
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T22:34:26.931596+00:00
-- url     : https://prove2.me/theorems/04663af8-d6c6-5935-9694-f84bf3e250f1
-- title:
--   Snc Coords: exists perm first
-- statement:
--   The Snc Coords construction uses the exists perm first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HasSncCoordsOfLocal.lean#L93-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HasSncCoordsOfLocal.lean#L93-L117

import Mathlib
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesExtendingRegularParameters
import Definitions.hex_0f.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KaehlerBasisSpreadsToNeighbourhoodStatement
import Definitions.hex_0b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothLocalRingFreeDifferentialsStatement
import Definitions.hex_73.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RegularSequenceGermsRegularLocalStatement
import Definitions.hex_1b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KaehlerBasisOnLocalizationAwayStatement
import Definitions.hex_cf.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSncCoordsOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Geo GlobalTheory.CompanionTheory.Geo.SncCoords
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R ReciprocityTheory.ChartRestriction.G.Geo.ResK

theorem GlobalTheory.CompanionTheory.Geo.SncCoords.exists_perm_first {D : ℕ} (E : Finset (Fin D)) :
    ∃ σ : Fin D ≃ Fin D, ∀ i : Fin D, (i : ℕ) < E.card ↔ σ i ∈ E := by sorry
