-- Prove2me | Theorems.hex_1c.hex_47.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_midpoint_lower
-- name    : QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_midpoint_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T02:34:44.65446+00:00
-- url     : https://prove2.me/theorems/1c47a513-b0ac-43e7-9868-77e8de716ffc
-- title:
--   BDL26 Replacement Embedding: folded Square midpoint lower
-- statement:
--   Midpoints in the lower affine triangle are computed from the actual endpoints.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L848-L854
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L848-L854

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
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_midpoint_lower (x q₀ q₁ z : E) {u₀ v₀ u₁ v₁ : ℝ}
    (h₀ : v₀ ≤ u₀) (h₁ : v₁ ≤ u₁) :
    (1 / 2 : ℝ) • (foldedSquare x q₀ q₁ z u₀ v₀ + foldedSquare x q₀ q₁ z u₁ v₁) =
      foldedSquare x q₀ q₁ z ((u₀ + u₁) / 2) ((v₀ + v₁) / 2) := by sorry
