-- Prove2me | Theorems.hex_37.hex_0d.Thm_GlobalTheory_CompanionTheory_Geo_SncCoordsSide_coordsStatement_side
-- name    : GlobalTheory.CompanionTheory.Geo.SncCoordsSide.coordsStatement_side
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:31:30.082479+00:00
-- url     : https://prove2.me/theorems/370d20ef-d34e-5a9c-8021-2cdbaf6fe71e
-- title:
--   Snc Coords Side: coords Statement side
-- statement:
--   The Snc Coords Side construction uses the coords Statement side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_cf.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSncCoordsOfLocal
import Definitions.hex_08.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Geo GlobalTheory.CompanionTheory.Geo.SncCoordsSide

theorem GlobalTheory.CompanionTheory.Geo.SncCoordsSide.coordsStatement_side : ReciprocityTheory.ChartRestriction.G.Geo.ResK.CoordsStatement := by sorry
