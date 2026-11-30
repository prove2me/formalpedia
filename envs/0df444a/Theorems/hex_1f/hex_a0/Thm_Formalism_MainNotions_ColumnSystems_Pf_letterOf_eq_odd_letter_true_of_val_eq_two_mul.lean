-- Prove2me | Theorems.hex_1f.hex_a0.Thm_Formalism_MainNotions_ColumnSystems_Pf_letterOf_eq_odd_letter_true_of_val_eq_two_mul
-- name    : Formalism.MainNotions.ColumnSystems.Pf.letterOf_eq_odd_letter_true_of_val_eq_two_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:13:35.132036+00:00
-- url     : https://prove2.me/theorems/1fa0f8db-bb4f-52a0-a4e1-9c78433c51ac
-- title:
--   Pf: letter Of eq odd letter true of val eq two mul
-- statement:
--   The Pf construction uses the letter Of eq odd letter true of val eq two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L247-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L247-L257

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

theorem Formalism.MainNotions.ColumnSystems.Pf.letterOf_eq_odd_letter_true_of_val_eq_two_mul (X : Loc) (j : Fin (numSeg X.TT)) (a : Fin (2 * segS X.TT j + 1 + 1)) (i : Fin (segS X.TT j))
    (h : a.val = 2 * i.val) : letterOf X j a = (topOdd X j i, true) := by sorry
