-- Prove2me | Theorems.hex_30.hex_a7.Thm_GlobalTheory_MomOne_OKArith_conj_w
-- name    : GlobalTheory.MomOne.OKArith.conj_w
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:16.813135+00:00
-- url     : https://prove2.me/theorems/30a78070-e885-4d29-9cd5-a9707075a82c
-- title:
--   OKArith: conj w
-- statement:
--   The OKArith construction uses the conj w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L20-L23

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith

theorem GlobalTheory.MomOne.OKArith.conj_w (d : ℕ) : conj (wK d) = 1 - wK d := by sorry
