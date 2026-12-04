-- Prove2me | Theorems.hex_20.hex_07.Thm_GlobalTheory_LeviCut_GridProof_keeps_mul
-- name    : GlobalTheory.LeviCut.GridProof.keeps_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:23:18.553541+00:00
-- url     : https://prove2.me/theorems/200746c4-29a7-5d46-accc-c91984db1b05
-- title:
--   Grid Proof: keeps mul
-- statement:
--   The Grid Proof construction uses the keeps mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L17-L18

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem GlobalTheory.LeviCut.GridProof.keeps_mul {P : W → Prop} {f g : Module.End ℚ W} (hf : Keeps P f) (hg : Keeps P g) : Keeps P (f * g) := by sorry
