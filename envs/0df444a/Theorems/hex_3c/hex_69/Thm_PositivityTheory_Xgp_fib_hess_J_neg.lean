-- Prove2me | Theorems.hex_3c.hex_69.Thm_PositivityTheory_Xgp_fib_hess_J_neg
-- name    : PositivityTheory.Xgp.fib_hess.J.neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:53:57.708985+00:00
-- url     : https://prove2.me/theorems/3c69160a-4274-49e3-938c-15324416443f
-- title:
--   J: neg
-- statement:
--   The J construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean#L122-L126

import Mathlib
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem PositivityTheory.Xgp.fib_hess.J.neg {f : E → ℝ} {z : E} {v : ℝ} {L : E → ℝ} {B : E → E → ℝ}
    (hf : J f z v L B) : J (fun y => -f y) z (-v) (fun u => -L u) (fun u w => -B u w) := by sorry
