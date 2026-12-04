-- Prove2me | Theorems.hex_42.hex_be.Thm_Formalism_IndefR_Rat_ratZOfTests
-- name    : Formalism.IndefR.Rat.ratZOfTests
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:30.845141+00:00
-- url     : https://prove2.me/theorems/42bef9ec-1d99-59d2-af7b-df731caec2ce
-- title:
--   Rat: rat ZOf Tests
-- statement:
--   The Rat construction uses the rat ZOf Tests property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RangeAdjointRat.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RangeAdjointRat.lean#L107-L115

import Mathlib
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_55.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_CoordRat
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData

theorem Formalism.IndefR.Rat.ratZOfTests : RatZOfTests := by sorry
