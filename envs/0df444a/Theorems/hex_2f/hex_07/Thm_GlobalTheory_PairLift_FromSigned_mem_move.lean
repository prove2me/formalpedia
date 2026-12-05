-- Prove2me | Theorems.hex_2f.hex_07.Thm_GlobalTheory_PairLift_FromSigned_mem_move
-- name    : GlobalTheory.PairLift.FromSigned.mem_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:44:00.775823+00:00
-- url     : https://prove2.me/theorems/2f071f68-56b7-5c5a-be95-7b4755575bdf
-- title:
--   From Signed: mem move
-- statement:
--   The From Signed construction uses the mem move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsRealThetaParameterPairThetaPartnerSignedParame.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsRealThetaParameterPairThetaPartnerSignedParame.lean#L81-L102

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_36.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.FromSigned

theorem GlobalTheory.PairLift.FromSigned.mem_move {P : SPar} {c c' y : ℚ} {s : Bool} (hc : ∀ x ∈ P, x.1 ≠ c) :
    (y, s) ∈ P.image (fun x => (x.1 - c + c', if x.1 < c then !x.2 else x.2)) ↔
      (0 < y - c' ∧ (y - c' + c, s) ∈ P) ∨ (y - c' < 0 ∧ (y - c' + c, !s) ∈ P) := by sorry
