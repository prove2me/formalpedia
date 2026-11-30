-- Prove2me | Theorems.hex_23.hex_be.Thm_QEC_Coding_MultiscaleDecoder_RZCoarseGraining_activeRegion_pairwiseDisjoint
-- name    : QEC.Coding.MultiscaleDecoder.RZCoarseGraining.activeRegion_pairwiseDisjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T13:26:59.215248+00:00
-- url     : https://prove2.me/theorems/23be24d3-6c55-49cd-83f6-1e0266e79496
-- title:
--   RZCoarse Graining: active Region pairwise Disjoint
-- statement:
--   The RZCoarse Graining construction uses the active Region pairwise Disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/Decoder/RZCoarseGraining.lean#L458-L468
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/Decoder/RZCoarseGraining.lean#L458-L468

import Definitions.hex_e4.hex_b5.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Multiscale
import Definitions.hex_a0.hex_1a.Def_QEC_Coding_FourDimensionalToricCode_Decoder_RZCoarseGraining
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.MultiscaleDecoder
open QEC.Coding.MultiscaleDecoder.RZCoarseGraining
open scoped BigOperators
universe u v
variable {depth : Nat}
variable {C0 C1 C2 : LevelIndex depth → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)]
  [∀ i, Fintype (C2 i)]
variable [∀ i, DecidableEq (C1 i)] [∀ i, DecidableEq (C2 i)]
variable {D : BDL26DecoderData depth C0 C1 C2}
variable {i : StepIndex depth}
variable {V : Type v} [Fintype V] [DecidableEq V]
open RZCoarseGrainingData

theorem QEC.Coding.MultiscaleDecoder.RZCoarseGraining.activeRegion_pairwiseDisjoint
    (A : RZCoarseGrainingData D i V)
    (sigma : D.family.Cochain2 i.succ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (C2 i.castSucc)))
      (activeRegion A sigma) := by sorry
