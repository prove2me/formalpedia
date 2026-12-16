-- Prove2me | Theorems.hex_37.hex_dc.Thm_GlobalTheory_RefSum_QuoShape_ranks_le
-- name    : GlobalTheory.RefSum.QuoShape.ranks_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:14:45.792564+00:00
-- url     : https://prove2.me/theorems/37dc51ea-0606-5037-8952-229ffa95f6ca
-- title:
--   Quo Shape: ranks le
-- statement:
--   The Quo Shape construction uses the ranks le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientWeightGapBounds.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientWeightGapBounds.lean#L58-L71

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
import Definitions.hex_37.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBar
import Definitions.hex_8c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthUnitSizeBounds
import Definitions.hex_7d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHoldsStatement
import Definitions.hex_ad.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExponentsDominantLastEntryOneDegreeStatement
import Definitions.hex_b8.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientWeightGapBounds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5a.hex_3f.Thm_GlobalTheory_MatchParts_ranks_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.QuoShape

theorem GlobalTheory.RefSum.QuoShape.ranks_le (D : D7) : 80 * D.R.f * D.R.r ^ 2 ≤ D.R.r * D.R.f ^ 2 * D.R.m ^ 2 * D.R.k * (D.R.f * D.R.r.choose 2) := by sorry
