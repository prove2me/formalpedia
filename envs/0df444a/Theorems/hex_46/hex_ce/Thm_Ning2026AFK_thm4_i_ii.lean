-- Prove2me | Theorems.hex_46.hex_ce.Thm_Ning2026AFK_thm4_i_ii
-- name    : Ning2026AFK.thm4_i_ii
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:17:52.131405+00:00
-- url     : https://prove2.me/theorems/46ce2d05-7068-59ad-94eb-90e7695afba9
-- title:
--   Theorem 4, (i) ⇒ (ii)
-- statement:
--   If $D(\mathbb Z_k^r)=r(k-1)+1$ for all $r\ge1$, then Conjecture 1 holds for loopless multigraphs with modulus $k$.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Proof of Theorem 4

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem thm4_i_ii (k : ℕ) (h : ∀ r : ℕ, 1 ≤ r → davenport k r = r * (k - 1) + 1) :
    AFKMulti k := by sorry

end Ning2026AFK
