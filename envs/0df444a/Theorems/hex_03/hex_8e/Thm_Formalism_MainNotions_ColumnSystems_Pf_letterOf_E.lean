-- Prove2me | Theorems.hex_03.hex_8e.Thm_Formalism_MainNotions_ColumnSystems_Pf_letterOf_E
-- name    : Formalism.MainNotions.ColumnSystems.Pf.letterOf_E
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:13:31.191593+00:00
-- url     : https://prove2.me/theorems/038e0166-9725-5560-a048-b5184dce74fc
-- title:
--   Pf: letter Of E
-- statement:
--   The Pf construction uses the letter Of E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L259-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L259-L270

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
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
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.letterOf_E (X : Loc) (j : Fin (numSeg X.TT)) (a : Fin (2 * segS X.TT j + 1 + 1)) (i : Fin (segS X.TT j))
    (h : a.val = 2 * i.val + 1) : letterOf X j a = (topOdd X j i, false) := by sorry
