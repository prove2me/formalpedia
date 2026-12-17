-- Prove2me | Theorems.hex_0b.hex_06.Thm_GlobalTheory_FlagCell2_TopPow_prod_smul_eq
-- name    : GlobalTheory.FlagCell2.TopPow.prod_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:14:32.997486+00:00
-- url     : https://prove2.me/theorems/0b06dab8-a622-5a17-ac2b-6b35ac8ff654
-- title:
--   Top Pow: prod smul eq
-- statement:
--   The Top Pow construction uses the prod smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DzWedgeDzbarSumPowCardEqFactorialDetProd.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DzWedgeDzbarSumPowCardEqFactorialDetProd.lean#L83-L85

import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DzWedgeDzbarSumPowCardEqFactorialDetProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCell2 GlobalTheory.FlagCell2.TopPow
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem GlobalTheory.FlagCell2.TopPow.prod_smul_eq {ι : Type} [Fintype ι] (c : ι → ℂ) (x : ι → R) :
    ∏ a, c a • x a = (∏ a, c a) • ∏ a, x a := by sorry
