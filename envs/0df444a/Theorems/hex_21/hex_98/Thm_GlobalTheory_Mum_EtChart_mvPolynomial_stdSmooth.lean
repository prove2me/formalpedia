-- Prove2me | Theorems.hex_21.hex_98.Thm_GlobalTheory_Mum_EtChart_mvPolynomial_stdSmooth
-- name    : GlobalTheory.Mum.EtChart.mvPolynomial_stdSmooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:37:17.742598+00:00
-- url     : https://prove2.me/theorems/2198dd40-7094-5c71-bf34-b1fab26d89ce
-- title:
--   Et Chart: mv Polynomial std Smooth
-- statement:
--   The Et Chart construction uses the mv Polynomial std Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChartProductAtClosedPointClosedFibre.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChartProductAtClosedPointClosedFibre.lean#L18-L35

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_b6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesDescendAlongProperMapStatement
import Definitions.hex_f8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointRangeEqFixedGroupImageStatement
import Definitions.hex_b7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemFibreOfGeometricLiftingStatement
import Definitions.hex_b7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCoordsLiftImmersionStatement
import Definitions.hex_51.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateMapEtaleNearProperFibreStatement
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenEtaleRestrictOfUniversallyClosedStatement
import Definitions.hex_5f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackMorphismRestrictImageOfRestrictRestricStatement
import Definitions.hex_80.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChartProductAtClosedPointClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EtChart

theorem GlobalTheory.Mum.EtChart.mvPolynomial_stdSmooth (R : Type) [CommRing R] (n : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension n R (MvPolynomial (Fin n) R) := by sorry
