-- Prove2me | Theorems.hex_29.hex_56.Thm_Formalism_MainNotions_Inhab_bTopOf_ge
-- name    : Formalism.MainNotions.Inhab.bTopOf_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:08.632302+00:00
-- url     : https://prove2.me/theorems/295655a7-c9bc-5bd9-9cc4-b81d5b57ff2a
-- title:
--   Inhab: b Top Of ge
-- statement:
--   The Inhab construction uses the b Top Of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/BTopOfGe.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/BTopOfGe.lean#L9-L29

import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_fe.hex_13.Def_Formalism_SharpRestriction_InertJacobiLevels_BTopOfGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.Inhab.bTopOf_ge {D : D7} (L : SizeData₂ D) (h : L.sc.x ^ L.sc.eps ≤ L.LaG) :
    L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.delta1 * L.sc.x ^ (2 * L.sc.eps) * L.sc.b' / (D.R.k : ℝ) ≤ bTopOf L := by sorry
