-- Prove2me | solution 1 for QEC.Coding.BDL26ReplacementEmbedding.rx_local_edge_midpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T00:48:48.740669+00:00
-- url     : https://prove2.me/submissions/f4b678c6-6cef-4d99-bf52-52edb8ef8b3e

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
open BDL26DecodingGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace QEC.Coding.BDL26ReplacementEmbedding
theorem _root_.solution (P : TannerSquarePresentation) (S : OddScale)
    (J : Vertex P → E) (x : P.X) (e : DoubleCylinderEdge P x S) :
    rxVertexPoint P S J (.q (.inl ⟨x, e⟩)) = (1 / 2 : ℝ) •
      (rxIntrinsicPoint P S J (.x x) (tannerDoubleCylinderEdgeStart P x S e) +
       rxIntrinsicPoint P S J (.x x) (tannerDoubleCylinderEdgeEnd P x S e)) := rfl
end QEC.Coding.BDL26ReplacementEmbedding
