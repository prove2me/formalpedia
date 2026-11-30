-- Prove2me | Theorems.hex_29.hex_48.Thm_GlobalTheory_BK_ringAct_X_pow
-- name    : GlobalTheory.BK.ringAct_X_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T18:07:40.424829+00:00
-- url     : https://prove2.me/theorems/294880a4-4189-4480-b684-6e8f9344fcba
-- title:
--   BK: ring Act X pow
-- statement:
--   The BK construction uses the ring Act X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/InstTameDescentExponentDataPadicThree.lean#L180-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/InstTameDescentExponentDataPadicThree.lean#L180-L182

import Mathlib
import Definitions.hex_d5.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConnPhiExtensionGeneratorEqZeta
import Definitions.hex_47.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InstTameDescentExponentDataPadicThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {K : Type} [NormedField K] (l : ℕ) {e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
  [NeZero a] [TameDescentExponentData K l e a]
variable {l}

theorem GlobalTheory.BK.ringAct_X_pow (g : TameGal K l e a) : ringAct g (fun _ => X ^ e) = fun _ => X ^ e := by sorry
