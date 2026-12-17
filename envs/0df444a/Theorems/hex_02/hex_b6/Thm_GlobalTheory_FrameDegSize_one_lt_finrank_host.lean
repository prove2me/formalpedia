-- Prove2me | Theorems.hex_02.hex_b6.Thm_GlobalTheory_FrameDegSize_one_lt_finrank_host
-- name    : GlobalTheory.FrameDegSize.one_lt_finrank_host
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:51:08.217608+00:00
-- url     : https://prove2.me/theorems/02b63908-0db6-5680-9902-b793003349eb
-- title:
--   Frame Deg Size: one lt finrank host
-- statement:
--   The Frame Deg Size construction uses the one lt finrank host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L77-L80

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.FrameDegSize

theorem GlobalTheory.FrameDegSize.one_lt_finrank_host (D : Formalism.BasicNotions.D7) : 1 < Module.finrank ℚ D.host.E := by sorry
