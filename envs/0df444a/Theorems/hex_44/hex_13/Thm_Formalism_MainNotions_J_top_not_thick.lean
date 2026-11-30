-- Prove2me | Theorems.hex_44.hex_13.Thm_Formalism_MainNotions_J_top_not_thick
-- name    : Formalism.MainNotions.J.top_not_thick
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:13:53.389354+00:00
-- url     : https://prove2.me/theorems/4413b4bc-5a5a-57fd-9aa6-89f439796b5f
-- title:
--   J: top not thick
-- statement:
--   The J construction uses the top not thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L31-L42

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.top_not_thick (D : D7) (τ : D.what₂.Tau) (h : flipTwoThree.IsTop D τ) : ¬ flipTwoThree.IsThick D τ := by sorry
