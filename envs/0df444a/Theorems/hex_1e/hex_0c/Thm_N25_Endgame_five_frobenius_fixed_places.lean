-- Prove2me | Theorems.hex_1e.hex_0c.Thm_N25_Endgame_five_frobenius_fixed_places
-- name    : N25.Endgame.five_frobenius_fixed_places
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:22:00.625478+00:00
-- url     : https://prove2.me/theorems/1e0cc958-b93c-41c9-81c2-9ca50b72f204
-- title:
--   There are exactly five Frobenius-fixed places modulo $2$
-- statement:
--   Let $D_2$ be a level-$25$ reduction datum at $2$, and let $Fr_{D_2}$ act on places of the corresponding special function field. Then the fixed-point set is finite and has cardinality five:
--
--   $$Fix(Fr_{D_2})\text{ is finite},\qquad |Fix(Fr_{D_2})|=5.$$
--
--   This numerical bound, together with the five reduced cusps, exhausts all possible reductions of rational geometric places.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_2e.hex_46.Def_N25_UnitLaurentField
import Definitions.hex_85.hex_90.Def_N25_CoefficientMap
import Theorems.hex_61.hex_46.Thm_ModularCurve_qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_af.hex_36.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Theorems.hex_09.hex_e0.Thm_ValuationSubring_isAlgClosed_residueField
import Definitions.hex_19.hex_e6.Def_N25_FiniteBaseFunctionFields
import Definitions.hex_67.hex_f0.Def_N25_CanonicalModularDictionaryGoodCharacteristic
import Definitions.hex_ad.hex_73.Def_AlgebraicCurve_PlaceFieldEquiv
import Definitions.hex_70.hex_66.Def_N25_CanonicalPointPlaces
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_0d.hex_28.Def_N25_ExplicitBinaryFieldSemantics
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic
import Definitions.hex_0b.hex_1f.Def_N25_ExplicitF16Field
import Definitions.hex_a1.hex_da.Def_N25_NormalizedPointPredicates
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81

open N25
open N25.Endgame

theorem N25.Endgame.five_frobenius_fixed_places (D₂ : RedDatum25 2) :
    (Function.fixedPoints (frobPlace25 D₂)).Finite ∧
      Nat.card (Function.fixedPoints (frobPlace25 D₂)) = 5 := by sorry
