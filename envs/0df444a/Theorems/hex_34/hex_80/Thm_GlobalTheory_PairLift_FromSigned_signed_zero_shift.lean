-- Prove2me | Theorems.hex_34.hex_80.Thm_GlobalTheory_PairLift_FromSigned_signed_zero_shift
-- name    : GlobalTheory.PairLift.FromSigned.signed_zero_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:47:53.679489+00:00
-- url     : https://prove2.me/theorems/34807543-5255-547e-a979-e589df500e7d
-- title:
--   From Signed: signed zero shift
-- statement:
--   The From Signed construction uses the signed zero shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsRealThetaParameterPairThetaPartnerSignedParame.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsRealThetaParameterPairThetaPartnerSignedParame.lean#L104-L108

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

theorem GlobalTheory.PairLift.FromSigned.signed_zero_shift {l₁ l₂ : List ℚ} {c : ℚ} {x : ℚ × Bool} (h : x ∈ signed l₁ l₂ 0) :
    (x.1 + c, x.2) ∈ signed l₁ l₂ c := by sorry
