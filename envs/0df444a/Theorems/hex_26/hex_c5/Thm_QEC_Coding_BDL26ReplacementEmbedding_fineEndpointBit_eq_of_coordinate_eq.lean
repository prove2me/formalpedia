-- Prove2me | Theorems.hex_26.hex_c5.Thm_QEC_Coding_BDL26ReplacementEmbedding_fineEndpointBit_eq_of_coordinate_eq
-- name    : QEC.Coding.BDL26ReplacementEmbedding.fineEndpointBit_eq_of_coordinate_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:39:03.779255+00:00
-- url     : https://prove2.me/theorems/26c50539-c584-4c03-8b64-450d5562f42c
-- title:
--   BDL26 Replacement Embedding: fine Endpoint Bit eq of coordinate eq
-- statement:
--   Equal actual fine coordinates have equal endpoint bits, including the last strip.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L2339-L2345
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L2339-L2345

import Definitions.hex_eb.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbedding
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementEmbedding
open scoped InnerProductSpace
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26QuantitativeBounds

theorem QEC.Coding.BDL26ReplacementEmbedding.fineEndpointBit_eq_of_coordinate_eq (S : OddScale) (i j : FineCoordinate S)
    (h : ((fineCoordinateEquiv S i).val : ℤ) = ((fineCoordinateEquiv S j).val : ℤ)) :
    fineEndpointBit S i = fineEndpointBit S j := by sorry
