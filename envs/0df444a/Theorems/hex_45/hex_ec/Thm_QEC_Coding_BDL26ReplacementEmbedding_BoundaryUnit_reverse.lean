-- Prove2me | Theorems.hex_45.hex_ec.Thm_QEC_Coding_BDL26ReplacementEmbedding_BoundaryUnit_reverse
-- name    : QEC.Coding.BDL26ReplacementEmbedding.BoundaryUnit.reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T02:40:46.11322+00:00
-- url     : https://prove2.me/theorems/45ec1038-2513-4c85-ae74-4cc1c7584f32
-- title:
--   Boundary Unit: reverse
-- statement:
--   Reversing the realized square swaps its boundary-edge directions without changing lengths.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L3289-L3294
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L3289-L3294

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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem QEC.Coding.BDL26ReplacementEmbedding.BoundaryUnit.reverse {x q₀ q₁ z : E} (h : BoundaryUnit x q₀ q₁ z) :
    BoundaryUnit z q₀ q₁ x := by sorry
