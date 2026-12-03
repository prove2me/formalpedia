-- Prove2me | Theorems.hex_3e.hex_e8.Thm_Formalism_L2_Forms_interlaceQ
-- name    : Formalism.L2.Forms.interlaceQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:33.429485+00:00
-- url     : https://prove2.me/theorems/3ee8e9cb-05cc-5e2c-8cc1-34b90d11296e
-- title:
--   Forms: interlace Q
-- statement:
--   The Forms construction uses the interlace Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean#L49-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean#L49-L131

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

theorem Formalism.L2.Forms.interlaceQ (R : Ranks) (h : HCParam R) (n : ℕ) (hn : n < R.N R.m - 1) :
    sgQ R h n ≤ lamQ R h n ∧ lamQ R h (n + 1) ≤ sgQ R h n := by sorry
