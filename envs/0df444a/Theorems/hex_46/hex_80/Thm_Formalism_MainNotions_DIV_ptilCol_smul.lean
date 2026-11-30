-- Prove2me | Theorems.hex_46.hex_80.Thm_Formalism_MainNotions_DIV_ptilCol_smul
-- name    : Formalism.MainNotions.DIV.ptilCol_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:19:38.223313+00:00
-- url     : https://prove2.me/theorems/46803aff-d8ce-5d94-a036-e0c789a6a31f
-- title:
--   DIV: ptil Col smul
-- statement:
--   The DIV construction uses the ptil Col smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/PerCol.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/PerCol.lean#L27-L31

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

theorem Formalism.MainNotions.DIV.ptilCol_smul {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} (P : PeriodMap R C)
    (c : ℂ) (f : C.cls 0 → C.Y 0 → ℂ) (F : P.Mt) : P.PtilCol (c • f) F = c * P.PtilCol f F := by sorry
