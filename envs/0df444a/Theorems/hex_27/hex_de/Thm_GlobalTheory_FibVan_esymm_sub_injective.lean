-- Prove2me | Theorems.hex_27.hex_de.Thm_GlobalTheory_FibVan_esymm_sub_injective
-- name    : GlobalTheory.FibVan.esymm_sub_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:32:14.916825+00:00
-- url     : https://prove2.me/theorems/27de357f-f669-5df5-a5fc-8a3dad5307e1
-- title:
--   Fib Van: esymm sub injective
-- statement:
--   The Fib Van construction uses the esymm sub injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullSecond.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullSecond.lean#L15-L25

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_65.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifferenceStatement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.FibVan

theorem GlobalTheory.FibVan.esymm_sub_injective :
    Function.Injective (aeval ![X 0 + X 1, X 0 * X 1] : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ) := by sorry
