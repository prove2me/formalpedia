-- Prove2me | Theorems.hex_01.hex_51.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_compl3_record
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.compl3_record
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:25.270872+00:00
-- url     : https://prove2.me/theorems/0151759b-350e-53ca-817e-c74662347784
-- title:
--   RBCompl3: compl3 record
-- statement:
--   The RBCompl3 construction uses the compl3 record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L217-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L217-L280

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

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.compl3_record (D : D7) (L : SizeData₂ D) (Z : DivX D) (Csz : ℝ) (P : ParameterChoice' D L) (S : SizesAt L) :
    Formalism.L2.DIV.Compl3 L Z Csz (20 + 6 / L.sc.eps) := by sorry
