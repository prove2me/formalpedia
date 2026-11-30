-- Prove2me | Theorems.hex_45.hex_5a.Thm_Formalism_ExponentWindows_G_graded_semilinear_holds
-- name    : Formalism.ExponentWindows.G.graded_semilinear_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:32:24.179242+00:00
-- url     : https://prove2.me/theorems/455a4b8b-f2d2-4740-9935-652e0c7db81c
-- title:
--   G: graded semilinear holds
-- statement:
--   The G construction uses the graded semilinear holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L924-L959
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L924-L959

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices

theorem Formalism.ExponentWindows.G.graded_semilinear_holds : GrdSemi := by sorry
