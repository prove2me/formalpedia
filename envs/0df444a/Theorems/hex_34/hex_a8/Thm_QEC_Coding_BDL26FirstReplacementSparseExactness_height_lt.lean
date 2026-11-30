-- Prove2me | Theorems.hex_34.hex_a8.Thm_QEC_Coding_BDL26FirstReplacementSparseExactness_height_lt
-- name    : QEC.Coding.BDL26FirstReplacementSparseExactness.height_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T07:13:44.557212+00:00
-- url     : https://prove2.me/theorems/34a8961b-df95-4250-838c-565a963b963a
-- title:
--   BDL26 First Replacement Sparse Exactness: height lt
-- statement:
--   The BDL26 First Replacement Sparse Exactness construction uses the height lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/BottomLocalFirstMinWeightComparison.lean#L100-L102
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/BottomLocalFirstMinWeightComparison.lean#L100-L102

import Definitions.hex_6d.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoderZero
import Definitions.hex_71.hex_99.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Equivalence
import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_86.hex_f7.Def_QEC_Coding_FiniteAlternatingConstruction_BottomLocalFirstMinWeightComparison
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FirstReplacementSparseExactness
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementCochainMaps BDL26RZMap1CoordinateBridge
open scoped Classical BigOperators

theorem QEC.Coding.BDL26FirstReplacementSparseExactness.height_lt (S : OddScale) (large : 16 ≤ S.half) (k : Fin 15) :
    (height S large k).val < S.half := by sorry
