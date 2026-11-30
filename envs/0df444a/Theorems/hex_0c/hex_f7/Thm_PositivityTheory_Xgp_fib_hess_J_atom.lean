-- Prove2me | Theorems.hex_0c.hex_f7.Thm_PositivityTheory_Xgp_fib_hess_J_atom
-- name    : PositivityTheory.Xgp.fib_hess.J.atom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:53:32.236808+00:00
-- url     : https://prove2.me/theorems/0cf792c1-42cd-512b-9552-03b51a35ab1e
-- title:
--   J: atom
-- statement:
--   The J construction uses the atom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean#L113-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean#L113-L120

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

theorem PositivityTheory.Xgp.fib_hess.J.atom {g : E → ℂ} {z : E} (hg : ContDiffAt ℝ 2 g z) (h0 : fderiv ℝ g z = 0)
    (l : ℂ →L[ℝ] ℝ) :
    J (fun y => l (g y)) z (l (g z)) (fun _ => 0)
      (fun u w => fderiv ℝ (fderiv ℝ (fun y => l (g y))) z u w) := by sorry
