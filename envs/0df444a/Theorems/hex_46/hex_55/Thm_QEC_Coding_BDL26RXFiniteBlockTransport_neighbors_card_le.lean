-- Prove2me | Theorems.hex_46.hex_55.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_neighbors_card_le
-- name    : QEC.Coding.BDL26RXFiniteBlockTransport.neighbors_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:32:15.397128+00:00
-- url     : https://prove2.me/theorems/4655f9f7-c965-4ae6-977c-14860dc9db59
-- title:
--   BDL26 RXFinite Block Transport: neighbors card le
-- statement:
--   The BDL26 RXFinite Block Transport construction uses the neighbors card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L539-L547
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L539-L547

import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFiniteBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXFiniteBlockTransport.neighbors_card_le (X0 : Finset (XCoord S i)) (Q0 : Finset (QCoord S i)) :
    (neighbors S depth i X0 Q0).card ≤ Q0.card + ∑ x ∈ X0, (incidentQ S depth i x).card := by sorry
