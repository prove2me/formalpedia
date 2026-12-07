-- Prove2me | Theorems.hex_37.hex_fa.Thm_GlobalTheory_WeilContF_continuous_mixed
-- name    : GlobalTheory.WeilContF.continuous_mixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:15.974437+00:00
-- url     : https://prove2.me/theorems/37fa9076-74c8-5c09-9de5-4e3775bbb13d
-- title:
--   Weil Cont F: continuous mixed
-- statement:
--   The Weil Cont F construction uses the continuous mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftStandardCharacterIndefinite.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftStandardCharacterIndefinite.lean#L15-L28

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftStandardCharacterIndefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeilContF
open Formalism.IndefR.DatumF

theorem GlobalTheory.WeilContF.continuous_mixed (K : Type) [Field K] [NumberField K] :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K) := by sorry
