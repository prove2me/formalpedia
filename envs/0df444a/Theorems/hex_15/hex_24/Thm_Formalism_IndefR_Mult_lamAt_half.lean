-- Prove2me | Theorems.hex_15.hex_24.Thm_Formalism_IndefR_Mult_lamAt_half
-- name    : Formalism.IndefR.Mult.lamAt_half
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:56:44.05369+00:00
-- url     : https://prove2.me/theorems/15242600-8db0-5d20-a8d1-b02ca0d975e9
-- title:
--   Mult: lam At half
-- statement:
--   The Mult construction uses the lam At half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L78-L85

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Mult.lamAt_half {R : Ranks} (h : HCParam R) (a : Fin R.r) :
    ∃ z : ℤ, ((lamAt h a : ℚ) : ℝ) - ((R.r : ℝ) - 1) / 2 = z := by sorry
