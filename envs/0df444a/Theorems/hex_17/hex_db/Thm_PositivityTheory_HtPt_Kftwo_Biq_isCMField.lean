-- Prove2me | Theorems.hex_17.hex_db.Thm_PositivityTheory_HtPt_Kftwo_Biq_isCMField
-- name    : PositivityTheory.HtPt.Kftwo.Biq.isCMField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:46.724488+00:00
-- url     : https://prove2.me/theorems/17db5de2-cedf-40a6-9e41-2208f87dc901
-- title:
--   Biq: is CMField
-- statement:
--   The Biq construction uses the is CMField property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L257-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L257-L292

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
include B

theorem PositivityTheory.HtPt.Kftwo.Biq.isCMField (hm : 0 < m) : IsCMField F := by sorry
