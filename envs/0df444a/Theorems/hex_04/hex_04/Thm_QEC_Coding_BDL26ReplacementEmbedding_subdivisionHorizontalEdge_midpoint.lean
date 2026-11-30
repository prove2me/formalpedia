-- Prove2me | Theorems.hex_04.hex_04.Thm_QEC_Coding_BDL26ReplacementEmbedding_subdivisionHorizontalEdge_midpoint
-- name    : QEC.Coding.BDL26ReplacementEmbedding.subdivisionHorizontalEdge_midpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:31:27.453203+00:00
-- url     : https://prove2.me/theorems/0404e132-2c6c-479b-8534-2e4e1784e4a9
-- title:
--   BDL26 Replacement Embedding: subdivision Horizontal Edge midpoint
-- statement:
--   Actual horizontal subdivision endpoints never cross the old diagonal in their interior.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L867-L903
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L867-L903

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

theorem QEC.Coding.BDL26ReplacementEmbedding.subdivisionHorizontalEdge_midpoint (P : TannerSquarePresentation) (S : OddScale)
    (J : Vertex P → E) (x : P.X) (f : XStarFace P x)
    (i : Fin S.half) (j : Fin (S.half + 1)) :
    (1 / 2 : ℝ) •
      (subdivisionVertexPoint P S J x
        (subdivisionEdgeStart P x S (subdivisionHorizontalEdge P x S f i j)) +
       subdivisionVertexPoint P S J x
        (subdivisionEdgeEnd P x S (subdivisionHorizontalEdge P x S f i j))) =
      facePoint P J f.1 ((2 * (i.val : ℝ) + 1) / S.ell)
        (2 * (j.val : ℝ) / S.ell) := by sorry
