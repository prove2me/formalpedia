-- Prove2me | Theorems.hex_15.hex_24.Thm_GlobalTheory_ColDepth_iInf_eq_of_approx
-- name    : GlobalTheory.ColDepth.iInf_eq_of_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:05:48.417748+00:00
-- url     : https://prove2.me/theorems/15245944-3f81-5074-bf00-9a4cba2d7967
-- title:
--   Col Depth: i Inf eq of approx
-- statement:
--   The Col Depth construction uses the i Inf eq of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnPolynomialLocalDepthEqPlaceDepth.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnPolynomialLocalDepthEqPlaceDepth.lean#L49-L56

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGermOnColumnsSameValueStatement
import Definitions.hex_8f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGermOnCopiesSameValueStatement
import Definitions.hex_50.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFactorDepthEqSumFactorDepthsStatement
import Definitions.hex_7b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDepthOverDvrEqOverClosedFieldStatement
import Definitions.hex_1d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnPolynomialLocalDepthEqPlaceDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
open GlobalTheory GlobalTheory.ColDepth
open GlobalTheory.FGDepth
variable {C : Type} [Field C] (v : AddValuation C (WithTop ℝ))

theorem GlobalTheory.ColDepth.iInf_eq_of_approx {S U : Type} (a : S → C) (b : U → C)
    (h1 : ∀ (s : S) (N : ℕ), ∃ t, ((N : ℝ) : WithTop ℝ) ≤ v (a s - b t))
    (h2 : ∀ (t : U) (N : ℕ), ∃ s, ((N : ℝ) : WithTop ℝ) ≤ v (a s - b t)) :
    ⨅ s, toE (v (a s)) = ⨅ t, toE (v (b t)) := by sorry
