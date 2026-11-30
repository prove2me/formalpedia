-- Prove2me | Theorems.hex_05.hex_b4.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_w
-- name    : PositivityTheory.HtPt.Kftwo.Biq.integral_w
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:00.805999+00:00
-- url     : https://prove2.me/theorems/05b4b8c4-6fa3-4ef2-bdfe-9c3a995bbc34
-- title:
--   Biq: integral w
-- statement:
--   The Biq construction uses the integral w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L124-L126

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)

theorem PositivityTheory.HtPt.Kftwo.Biq.integral_w : IsIntegral ℤ B.w := by sorry
