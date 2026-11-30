-- Prove2me | Theorems.hex_15.hex_a3.Thm_Formalism_L2_Forms_eN_eq
-- name    : Formalism.L2.Forms.eN_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:47:24.657051+00:00
-- url     : https://prove2.me/theorems/15a3cabe-bb6a-5af9-be9f-27bac6f25b30
-- title:
--   Forms: e N eq
-- statement:
--   The Forms construction uses the e N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean#L14-L14

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace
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

theorem Formalism.L2.Forms.eN_eq {R : Ranks} (h : HCParam R) (j : ℕ) (hj : j < R.m) : h.e ⟨j, hj⟩ = eN h j := by sorry
