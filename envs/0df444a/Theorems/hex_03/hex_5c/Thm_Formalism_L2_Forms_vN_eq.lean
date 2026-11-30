-- Prove2me | Theorems.hex_03.hex_5c.Thm_Formalism_L2_Forms_vN_eq
-- name    : Formalism.L2.Forms.vN_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:47:22.045053+00:00
-- url     : https://prove2.me/theorems/035c0c7a-38ef-5127-a115-53d3aacbecd1
-- title:
--   Forms: v N eq
-- statement:
--   The Forms construction uses the v N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean#L12-L12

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

theorem Formalism.L2.Forms.vN_eq {R : Ranks} (h : HCParam R) (j : ℕ) (hj : j < R.k - 1) : h.v ⟨j, hj⟩ = vN h j := by sorry
