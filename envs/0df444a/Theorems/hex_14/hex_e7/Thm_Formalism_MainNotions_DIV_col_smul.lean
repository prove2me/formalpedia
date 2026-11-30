-- Prove2me | Theorems.hex_14.hex_e7.Thm_Formalism_MainNotions_DIV_col_smul
-- name    : Formalism.MainNotions.DIV.col_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:20:17.117311+00:00
-- url     : https://prove2.me/theorems/14e73776-7efd-5ec4-b583-20f81f2bfb5e
-- title:
--   DIV: col smul
-- statement:
--   The DIV construction uses the col smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/PerCol.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/PerCol.lean#L24-L25

import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_ee.hex_4e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_PerCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV

theorem Formalism.MainNotions.DIV.col_smul {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc)
    (c : ℂ) (f : C.cls 0 → C.Y 0 → ℂ) : C.col (c • f) = c • C.col f := by sorry
