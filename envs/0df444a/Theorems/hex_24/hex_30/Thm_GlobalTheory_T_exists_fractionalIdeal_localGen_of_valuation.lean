-- Prove2me | Theorems.hex_24.hex_30.Thm_GlobalTheory_T_exists_fractionalIdeal_localGen_of_valuation
-- name    : GlobalTheory.T.exists_fractionalIdeal_localGen_of_valuation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:29:05.433856+00:00
-- url     : https://prove2.me/theorems/24303811-ba4c-52ab-8571-494acaf64ab7
-- title:
--   T: exists fractional Ideal local Gen of valuation
-- statement:
--   The T construction uses the exists fractional Ideal local Gen of valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFractionalIdealLocalGenOfValuationStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFractionalIdealLocalGenOfValuationStatement.lean#L12-L13

import Mathlib
import Definitions.hex_4f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealLocalGenOfValuation
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealLocalGenOfValuationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_fractionalIdeal_localGen_of_valuation : ∀ (K : Type) [Field K] [NumberField K] (oa : HeightOneSpectrum (𝓞 K) → ℤ), (Function.support oa).Finite → ∃ I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K, I ≠ 0 ∧ ∀ (p : HeightOneSpectrum (𝓞 K)) (a : K), p.valuation K a = WithZero.exp (-oa p) → IsLocGen p a I := by sorry
