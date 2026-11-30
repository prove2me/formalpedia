-- Prove2me | Theorems.hex_13.hex_87.Thm_QEC_Coding_BDL26RXQBlockTransport_updated_add_map1
-- name    : QEC.Coding.BDL26RXQBlockTransport.updated_add_map1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T06:47:18.64978+00:00
-- url     : https://prove2.me/theorems/1387da9a-74b9-4d36-9bd0-c76068c6bfb0
-- title:
--   BDL26 RXQBlock Transport: updated add map1
-- statement:
--   The BDL26 RXQBlock Transport construction uses the updated add map1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXQBlockTransport.lean#L558-L565
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXQBlockTransport.lean#L558-L565

import Definitions.hex_51.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXErrorPullback
import Definitions.hex_cb.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RXQBlockTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXQBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXQBlockTransport.updated_add_map1 (a : Upper S depth i) (w : Lower S depth i) :
    updated S depth i h a (a+((indexedDecoderData S depth).selectedMap i).map1 w) =
      ((indexedDecoderData S depth).selectedMap i).map1 w := by sorry
