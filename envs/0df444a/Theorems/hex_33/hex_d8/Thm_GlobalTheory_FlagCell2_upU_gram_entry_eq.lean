-- Prove2me | Theorems.hex_33.hex_d8.Thm_GlobalTheory_FlagCell2_upU_gram_entry_eq
-- name    : GlobalTheory.FlagCell2.upU_gram_entry_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:26:07.173781+00:00
-- url     : https://prove2.me/theorems/33d87d66-aeb2-5dc0-bdf8-9c7366885810
-- title:
--   Flag Cell2: up U gram entry eq
-- statement:
--   The Flag Cell2 construction uses the up U gram entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSquaredLengthUpperUnitriangularGramEqOfAgr.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSquaredLengthUpperUnitriangularGramEqOfAgr.lean#L22-L26

import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_bb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSquaredLengthUpperUnitriangularGramEqOfAgr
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
open GlobalTheory GlobalTheory.FlagCell2

theorem GlobalTheory.FlagCell2.upU_gram_entry_eq {s : ℕ} (G : Matrix (Fin s) (Fin s) ℂ) (y y' : Low s → ℂ) (i : Fin s)
    (h : ∀ j : Low s, j.1.2 ≤ i → y' j = y j) (a c : Fin s) (ha : a ≤ i) (hc : c ≤ i) :
    (upU y' * G * (upU y')ᴴ) a c = (upU y * G * (upU y)ᴴ) a c := by sorry
