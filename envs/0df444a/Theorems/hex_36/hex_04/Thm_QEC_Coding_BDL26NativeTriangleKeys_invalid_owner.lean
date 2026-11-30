-- Prove2me | Theorems.hex_36.hex_04.Thm_QEC_Coding_BDL26NativeTriangleKeys_invalid_owner
-- name    : QEC.Coding.BDL26NativeTriangleKeys.invalid_owner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T01:37:39.133685+00:00
-- url     : https://prove2.me/theorems/36042c10-e9be-4967-a783-40716dd0d569
-- title:
--   BDL26 Native Triangle Keys: invalid owner
-- statement:
--   The BDL26 Native Triangle Keys construction uses the invalid owner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeTriangleKeys.lean#L430-L439
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeTriangleKeys.lean#L430-L439

import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeTriangleKeys
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RandomPerturbation
open BDL26DecodingGraph
noncomputable section

theorem QEC.Coding.BDL26NativeTriangleKeys.invalid_owner (S : OddScale) (n : ℕ) (c : Code)
    (h : (BDL26NativePresentationGenerator.setupQ S n).1.data.frame.nf≤c.owner) :
    (keyOfCodeQ S n c).1=none := by sorry
