-- Prove2me | Theorems.hex_3f.hex_18.Thm_GlobalTheory_SignedHC_liftMinus_eq_negate
-- name    : GlobalTheory.SignedHC.liftMinus_eq_negate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:15.128002+00:00
-- url     : https://prove2.me/theorems/3f18cb8d-3256-50a3-9df9-7a1c3b9725ab
-- title:
--   Signed HC: lift Minus eq negate
-- statement:
--   The Signed HC construction uses the lift Minus eq negate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L353-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L353-L355

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.liftMinus_eq_negate (c : ℚ) (t : ℕ) (S : SPar) : liftMinus c t S = negate (liftPlus (-c) t (negate S)) := by sorry
