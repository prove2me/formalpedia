-- Prove2me | Theorems.hex_2c.hex_64.Thm_GlobalTheory_JSW_Cut_act_zero
-- name    : GlobalTheory.JSW.Cut.act_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:27:50.131218+00:00
-- url     : https://prove2.me/theorems/2c64532a-c255-524f-9527-4bc06de75b57
-- title:
--   Cut: act zero
-- statement:
--   The Cut construction uses the act zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L22-L23

import Mathlib
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin
variable {G : Type} [Monoid G]

theorem GlobalTheory.JSW.Cut.act_zero (f : G → ℂ) (g : G) : act (0 : G →₀ ℂ) f g = 0 := by sorry
