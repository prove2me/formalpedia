-- Prove2me | Theorems.hex_25.hex_26.Thm_JezernikReineke2026_prop_3_9
-- name    : JezernikReineke2026.prop_3_9
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:34.248326+00:00
-- url     : https://prove2.me/theorems/25260342-0c63-5ce7-89ce-96ba93e25875
-- title:
--   Proposition 3.9 (first moment): E X tends to lambda_q
-- statement:
--   With d = F_{2j}, r = F_{2j-2}, n = 2d: the expected number of witnesses tends to lambda_q.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, Proposition 3.9

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem prop_3_9 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Filter.Tendsto (fun j => mean F 2 (2 * Nat.fib (2 * j))
        (fun T => (numWitnesses F T (Nat.fib (2 * j)) (Nat.fib (2 * j - 2)) : ℝ)))
      Filter.atTop (nhds (lam (Fintype.card F))) := by
  sorry

end JezernikReineke2026
