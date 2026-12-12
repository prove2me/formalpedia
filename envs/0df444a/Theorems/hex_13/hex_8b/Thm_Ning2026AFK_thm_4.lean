-- Prove2me | Theorems.hex_13.hex_8b.Thm_Ning2026AFK_thm_4
-- name    : Ning2026AFK.thm_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:14:08.650729+00:00
-- url     : https://prove2.me/theorems/138ba7d4-9944-56ca-a8bc-de86ed06ebc2
-- title:
--   Theorem 4: the conjecture is equivalent to the Davenport equality
-- statement:
--   For $k\ge3$ the following are equivalent: (i) $D(\mathbb Z_k^r)=r(k-1)+1$ for every $r\ge1$; (ii) Conjecture 1 for loopless multigraphs; (iii) Conjecture 1 for simple bipartite graphs.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Theorem 4

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem thm_4 (k : ℕ) (hk : 3 ≤ k) :
    ((∀ r : ℕ, 1 ≤ r → davenport k r = r * (k - 1) + 1) ↔ AFKMulti k) ∧
      (AFKMulti k ↔ AFKBip k) := by sorry

end Ning2026AFK
