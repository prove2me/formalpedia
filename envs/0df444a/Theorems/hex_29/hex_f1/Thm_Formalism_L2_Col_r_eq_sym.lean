-- Prove2me | Theorems.hex_29.hex_f1.Thm_Formalism_L2_Col_r_eq_sym
-- name    : Formalism.L2.Col.r_eq_sym
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:30:38.508839+00:00
-- url     : https://prove2.me/theorems/29f1bd0f-23e4-5635-9c49-12b7e8a30622
-- title:
--   Col: r eq sym
-- statement:
--   The Col construction uses the r eq sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L230-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L230-L233

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
open Formalism.BasicNotions (Ranks)

theorem Formalism.L2.Col.r_eq_sym (R : Ranks) : R.r = R.k + 2 * R.rS + 1 := by sorry
