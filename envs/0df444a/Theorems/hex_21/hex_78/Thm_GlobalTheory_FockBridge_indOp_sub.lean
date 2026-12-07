-- Prove2me | Theorems.hex_21.hex_78.Thm_GlobalTheory_FockBridge_indOp_sub
-- name    : GlobalTheory.FockBridge.indOp_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:41:43.817095+00:00
-- url     : https://prove2.me/theorems/21785e64-7970-50c1-b18a-ca1551060328
-- title:
--   Fock Bridge: ind Op sub
-- statement:
--   The Fock Bridge construction uses the ind Op sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdaptedFrame.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdaptedFrame.lean#L53-L56

import Mathlib
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.FockBridge
variable {T P : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup P] [Module ℂ P]

theorem GlobalTheory.FockBridge.indOp_sub {q : T →ₗ[ℂ] P} {L L' : Module.End ℂ T} (hq : Function.Surjective q) (h : Keeps q L)
    (h' : Keeps q L') : indOp q (L - L') = indOp q L - indOp q L' := by sorry
