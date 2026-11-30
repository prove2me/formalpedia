-- Prove2me | Theorems.hex_3e.hex_01.Thm_Formalism_MainNotions_Nc_nonneg
-- name    : Formalism.MainNotions.Nc_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:07:46.358317+00:00
-- url     : https://prove2.me/theorems/3e0142ca-ee84-54ca-b41a-91ac5484b6e1
-- title:
--   Main Notions: Nc nonneg
-- statement:
--   The Main Notions construction uses the Nc nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins.lean#L12-L15

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.D5

theorem Formalism.MainNotions.Nc_nonneg {D : D7} (L : SizeData₂ D) : 0 ≤ L.Nc := by sorry
