-- Prove2me | Theorems.hex_0f.hex_eb.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_lt_succ
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sum_lt_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:41:01.98303+00:00
-- url     : https://prove2.me/theorems/0feb8f2c-eedc-549e-aab9-379db2329b59
-- title:
--   Pf: sum lt succ
-- statement:
--   The Pf construction uses the sum lt succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/UpperCountOfTopRows.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/UpperCountOfTopRows.lean#L20-L39

import Definitions.hex_8c.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RestCountUpOfSTop
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.sum_lt_succ (f : Fin s → ℤ) (i : Fin s) :
    (∑ x : Fin s, if x.val < i.val + 1 then f x else 0) = (∑ x : Fin s, if x.val < i.val then f x else 0) + f i := by sorry
