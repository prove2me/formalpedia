-- Prove2me | Theorems.hex_15.hex_c8.Thm_QEC_Coding_BDL26RXQConcreteCoherence_qComponentIndex_owner
-- name    : QEC.Coding.BDL26RXQConcreteCoherence.qComponentIndex_owner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T07:35:25.110019+00:00
-- url     : https://prove2.me/theorems/15c8fd62-b717-477e-983e-a7d21002dbba
-- title:
--   BDL26 RXQConcrete Coherence: q Component Index owner
-- statement:
--   The BDL26 RXQConcrete Coherence construction uses the q Component Index owner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/RXQConcreteCoherence.lean#L240-L244
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/RXQConcreteCoherence.lean#L240-L244

import Definitions.hex_cb.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RXQBlockTransport
import Definitions.hex_5d.hex_ff.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_RXQConcreteCoherence
import Theorems.hex_14.hex_b2.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary1_canonicalBasis_apply
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary1_canonicalBasis_apply


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXQConcreteCoherence
open MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData (cqComponentTotal)
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26DecodingGraph BDL26IndexedDecoder BDL26AlternatingCochain
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXDecoderAdapter
open BDL26RZMap1CoordinateBridge
  (tannerCoboundary0 tannerCoboundary1 tannerCoboundary1_canonicalBasis_apply)
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)

theorem QEC.Coding.BDL26RXQConcreteCoherence.qComponentIndex_owner (h : i.val%2=0)
    (sigma : (indexedFamily S depth).Syndrome i.succ)
    (q : (state S i.val).presentation.Q) :
    componentOwner S depth i h sigma (qComponentIndex S depth i h sigma q)=.inr (.inl q) := by sorry
