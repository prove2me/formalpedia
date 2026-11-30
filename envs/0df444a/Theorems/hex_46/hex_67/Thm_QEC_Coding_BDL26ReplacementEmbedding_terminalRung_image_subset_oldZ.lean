-- Prove2me | Theorems.hex_46.hex_67.Thm_QEC_Coding_BDL26ReplacementEmbedding_terminalRung_image_subset_oldZ
-- name    : QEC.Coding.BDL26ReplacementEmbedding.terminalRung_image_subset_oldZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:30:13.952581+00:00
-- url     : https://prove2.me/theorems/4667f212-2059-40fe-8fcc-1be5724d4529
-- title:
--   BDL26 Replacement Embedding: terminal Rung image subset old Z
-- statement:
--   Both actual terminal-rung families are contained in the actual old-Z face image.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L669-L682
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementEmbeddingCoordinates.lean#L669-L682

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

theorem QEC.Coding.BDL26ReplacementEmbedding.terminalRung_image_subset_oldZ (P : TannerSquarePresentation) (S : OddScale)
    (J : Vertex P → E) (f : P.Face) (side copy : BDL26FiniteTannerSquare.Two) :
    rxFaceImage P S J (terminalRungFace P S f side copy) ⊆
      rxFaceImage P S J (.inr (.inr (f, copy))) := by sorry
