-- Prove2me | Theorems.hex_06.hex_28.Thm_BB5_S4_upper_bound
-- name    : BB5.S4_upper_bound
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-09T16:33:53.118184+00:00
-- url     : https://prove2.me/theorems/06283970-28ec-5ecd-a48e-dac3eae9f0e7
-- title:
--   Upper bound $S(4) \le 107$
-- statement:
--   Every 4-state, 2-symbol Turing machine that halts when started on the all-zero tape does so within $107$ steps; that is, $S(4) \le 107$. This is the hard half of $S(4)=107$, which Brady proved in 1983 and the Coq-BB5 decider pipeline re-established.
-- source:
--   The bbchallenge Collaboration, Determination of the fifth Busy Beaver value, arXiv:2509.12337, Theorem 6.3 (S(4) = 107; confirms A. Brady, Math. Comp. 40 (1983)); Coq-BB5 https://github.com/ccz181078/Coq-BB5

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver

namespace BB5

/-- Upper bound for the fourth Busy Beaver value: S(4) ≤ 107. -/
theorem S4_upper_bound : FCP.BusyBeaver.BB 4 ≤ 107 := by
  sorry

end BB5
