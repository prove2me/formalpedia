-- Prove2me | Theorems.hex_39.hex_7f.Thm_CountingLinExt33_duality
-- name    : CountingLinExt33.duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:18:27.369024+00:00
-- url     : https://prove2.me/theorems/397f0ca8-4345-5e0a-b8aa-c6e4a018fa13
-- title:
--   §3.2, §5 — the dual poset preserves $e(P)$ and $G(P)$ and exchanges $\Lambda$ with $Y$
-- statement:
--   Let $P^{*}=(V,>_P)$ be the dual poset and $B\subseteq V$. Then $e(P^{*})=e(P)$, $B$ is an antichain of $P^{*}$ if and only if it is an antichain of $P$, the sets $\Lambda$ and $Y$ defined from $B$ are exchanged, and $G(P^{*})=G(P)$. (This is what allows the assumption $|Y|\le k/2$ in (3), and $|Y|\le r/2$ in §5.)
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.2, p. 3 (before (3)); §5, p. 9

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem duality (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n)) :
    extensionCount (dualOrder P) = extensionCount P ∧
    (Antichain (dualOrder P) B ↔ Antichain P B) ∧
    lowerCore (dualOrder P) B = upperCore P B ∧
    upperCore (dualOrder P) B = lowerCore P B ∧
    comparability (dualOrder P) = comparability P := by sorry

end CountingLinExt33
