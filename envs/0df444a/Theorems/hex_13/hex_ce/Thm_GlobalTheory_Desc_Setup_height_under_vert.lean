-- Prove2me | Theorems.hex_13.hex_ce.Thm_GlobalTheory_Desc_Setup_height_under_vert
-- name    : GlobalTheory.Desc.Setup.height_under_vert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:57:22.309873+00:00
-- url     : https://prove2.me/theorems/13cebf29-76c0-58bb-b6d7-0336c3dce15e
-- title:
--   Setup: height under vert
-- statement:
--   The Setup construction uses the height under vert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForallMemRegularChartIffHeightOnePrimes.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForallMemRegularChartIffHeightOnePrimes.lean#L22-L42

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_ed.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrimeStatement
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallMemRegularChartIffHeightOnePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc

theorem GlobalTheory.Desc.Setup.height_under_vert (σ : Setup) (x : Sp σ.R) (z : (σ.C x).G.left)
    (hz : Vert (σ.C x).G.hom (σ.ρ x σ.f) z) :
    (spMap (σ.ρ x) ((σ.C x).G.hom z)).asIdeal.height = 1 := by sorry
