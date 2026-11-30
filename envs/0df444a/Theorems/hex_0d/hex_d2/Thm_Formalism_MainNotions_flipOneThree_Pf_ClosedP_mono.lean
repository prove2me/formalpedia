-- Prove2me | Theorems.hex_0d.hex_d2.Thm_Formalism_MainNotions_flipOneThree_Pf_ClosedP_mono
-- name    : Formalism.MainNotions.flipOneThree.Pf.ClosedP.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:14:14.063394+00:00
-- url     : https://prove2.me/theorems/0dd2fafd-beef-44c0-a7e2-c134af888ee9
-- title:
--   Closed P: mono
-- statement:
--   The Closed P construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIFamilyOfClosedForm.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIFamilyOfClosedForm.lean#L19-L23

import Definitions.hex_03.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TheoremIOfLatticeFunctorComparison
import Definitions.hex_81.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TheoremIFamilyOfClosedForm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.ClosedP.mono {P Q : ℝ → ℝ → ℝ → Prop} (h : ClosedP P) (hPQ : ∀ a b c, P a b c → Q a b c) : ClosedP Q := by sorry
