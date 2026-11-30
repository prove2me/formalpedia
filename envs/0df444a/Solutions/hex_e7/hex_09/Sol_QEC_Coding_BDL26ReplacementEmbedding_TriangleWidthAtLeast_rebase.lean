-- Prove2me | solution 1 for QEC.Coding.BDL26ReplacementEmbedding.TriangleWidthAtLeast.rebase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T21:14:34.644369+00:00
-- url     : https://prove2.me/submissions/08d5f3ac-ad65-4bb4-bfec-287b448b4101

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
namespace QEC.Coding.BDL26ReplacementEmbedding
namespace TriangleWidthAtLeast
theorem _root_.solution {b c : E} {delta : ℝ}
    (h : TriangleWidthAtLeast b c delta) : TriangleWidthAtLeast (c - b) (-b) delta := by
  constructor
  · intro t ht0 ht1
    have he : -b - t • (c - b) = -((1 - t) • b + t • c) := by module
    rw [he, norm_neg]
    exact h.2.2 t ht0 ht1
  constructor
  · intro t ht0 ht1
    have he : (c - b) - t • (-b) = c - (1 - t) • b := by module
    rw [he]
    exact h.1 (1 - t) (by linarith) (by linarith)
  · intro t ht0 ht1
    have he : (1 - t) • (c - b) + t • (-b) = -(b - (1 - t) • c) := by module
    rw [he, norm_neg]
    exact h.2.1 (1 - t) (by linarith) (by linarith)
end TriangleWidthAtLeast
end QEC.Coding.BDL26ReplacementEmbedding
