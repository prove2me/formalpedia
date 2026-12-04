-- Prove2me | Theorems.hex_13.hex_64.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_rbCompl3
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.rbCompl3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:21:44.999574+00:00
-- url     : https://prove2.me/theorems/13648031-06c8-5dfc-b566-95e47bfb2121
-- title:
--   RBCompl3: rb Compl3
-- statement:
--   The RBCompl3 construction uses the rb Compl3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L282-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L282-L287

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.rbCompl3 {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) :
    ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.L2.DIV.Compl3 (Fm.L x i) (Fm.X x i) Fm.Csz C := by sorry
