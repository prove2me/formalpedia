-- Prove2me | Theorems.hex_06.hex_6c.Thm_Formalism_MainNotions_LemmaBAlt_app_lt
-- name    : Formalism.MainNotions.LemmaBAlt.app_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:50:13.391088+00:00
-- url     : https://prove2.me/theorems/066c326d-272a-5497-9785-855efa289b64
-- title:
--   Lemma BAlt: app lt
-- statement:
--   The Lemma BAlt construction uses the app lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L9-L13

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.app_lt {r K : ℕ} (u : Fin r → ℤ) (v : Fin K → ℤ) (x : Fin (r + K)) (h : x.val < r) :
    Fin.append u v x = u ⟨x.val, h⟩ := by sorry
