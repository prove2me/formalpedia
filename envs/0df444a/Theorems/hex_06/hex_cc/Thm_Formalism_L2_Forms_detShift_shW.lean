-- Prove2me | Theorems.hex_06.hex_cc.Thm_Formalism_L2_Forms_detShift_shW
-- name    : Formalism.L2.Forms.detShift_shW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:39:11.710212+00:00
-- url     : https://prove2.me/theorems/06ccee0c-2371-5ff3-804d-202736a56499
-- title:
--   Forms: det Shift sh W
-- statement:
--   The Forms construction uses the det Shift sh W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/DetShiftShW.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/DetShiftShW.lean#L20-L21

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_5d.hex_e0.Def_Formalism_LocalToGlobal_HermitianForms_DetShiftShW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions
variable {N : ℕ}

theorem Formalism.L2.Forms.detShift_shW (l : DomWeight N) (c : ℤ) (hN : 0 < N) : (shW l c).detShift = l.detShift - c := by sorry
