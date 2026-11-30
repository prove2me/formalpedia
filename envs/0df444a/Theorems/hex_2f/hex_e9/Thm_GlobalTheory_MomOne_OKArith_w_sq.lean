-- Prove2me | Theorems.hex_2f.hex_e9.Thm_GlobalTheory_MomOne_OKArith_w_sq
-- name    : GlobalTheory.MomOne.OKArith.w_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:45:12.723135+00:00
-- url     : https://prove2.me/theorems/2fe9413a-6cf5-416f-abd0-0c55fbb1ff1a
-- title:
--   OKArith: w sq
-- statement:
--   The OKArith construction uses the w sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L15-L18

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

theorem GlobalTheory.MomOne.OKArith.w_sq {d k : ℕ} (hk : 4 * k = d + 1) : wK d ^ 2 = wK d - k := by sorry
