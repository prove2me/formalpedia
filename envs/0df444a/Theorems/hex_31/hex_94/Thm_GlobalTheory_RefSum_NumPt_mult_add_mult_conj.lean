-- Prove2me | Theorems.hex_31.hex_94.Thm_GlobalTheory_RefSum_NumPt_mult_add_mult_conj
-- name    : GlobalTheory.RefSum.NumPt.mult_add_mult_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:13:48.568345+00:00
-- url     : https://prove2.me/theorems/31942412-b73e-5c22-a374-df47c3f3ee8c
-- title:
--   Num Pt: mult add mult conj
-- statement:
--   The Num Pt construction uses the mult add mult conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetNumberQuotientBounds.lean#L135-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetNumberQuotientBounds.lean#L135-L137

import Mathlib
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ad.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExponentsDominantLastEntryOneDegreeStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientWeightGapBoundsStatement
import Definitions.hex_ef.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthUnitSizeBoundsStatement
import Definitions.hex_fc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultAddMultConj
import Definitions.hex_8a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetNumberQuotientBounds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_ConjugateMultiplicitySum_mult_add_mult_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.NumPt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.RefSum.NumPt.mult_add_mult_conj (D : Datum H) (τ : E →+* ℂ) :
    D.mult τ + D.mult (ReciprocityTheory.ChartRestriction.G.Geo.Tor.conjEmb τ) = D.p + D.q := by sorry
