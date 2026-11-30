-- Prove2me | Theorems.hex_34.hex_5f.Thm_Formalism_MainNotions_ColumnSystems_Pf_Strip_anti_right
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Strip.anti_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:47.361507+00:00
-- url     : https://prove2.me/theorems/345fba1a-b65f-5b15-a393-a5aabf489f6d
-- title:
--   Strip: anti right
-- statement:
--   The Strip construction uses the anti right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L45-L46

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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

theorem Formalism.MainNotions.ColumnSystems.Pf.Strip.anti_right {r : ℕ} {nu mu : Fin r → ℤ} {g : ℕ} (h : Strip nu mu g) : Antitone mu := by sorry
