-- Prove2me | Theorems.hex_12.hex_3f.Thm_Formalism_MainNotions_DIV_HookProducts_FunSharp_lambda_zero_le_four_b
-- name    : Formalism.MainNotions.DIV.HookProducts.FunSharp.lambda_zero_le_four_b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:26.669313+00:00
-- url     : https://prove2.me/theorems/123f81c4-b66b-5229-b265-c7cba199ac5d
-- title:
--   Fun Sharp: lambda zero le four b
-- statement:
--   The Fun Sharp construction uses the lambda zero le four b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/LambdaZeroLeFourB.lean#L11-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/LambdaZeroLeFourB.lean#L11-L83

import Mathlib
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_76.hex_38.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LambdaZeroLeFourB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.FunSharp
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.HookProducts.FunSharp.lambda_zero_le_four_b {D : D7} (L : SizeData₂ D) (hS : SizesAt L) : lam0 D ≤ 4 * L.sc.b := by sorry
