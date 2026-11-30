-- Prove2me | Theorems.hex_01.hex_8f.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_lower_lattice
-- name    : QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_lower_lattice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:34:34.478198+00:00
-- url     : https://prove2.me/theorems/018f3384-db9a-4ddb-98b2-4b60845a5ec1
-- title:
--   BDL26 Replacement Embedding: folded Square lower lattice
-- statement:
--   The actual lower affine chart has an explicit injective integer lattice index.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1411-L1418
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L1411-L1418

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

theorem QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_lower_lattice (x q₀ q₁ z : E) {ell : ℝ}
    (hell : 0 < ell) (m n : ℤ) (hnm : n ≤ m) :
    foldedSquare x q₀ q₁ z ((m : ℝ) / ell) ((n : ℝ) / ell) =
      triangleLatticeAnchor x (q₀ - x) (z - x) ell (m - n, n) := by sorry
