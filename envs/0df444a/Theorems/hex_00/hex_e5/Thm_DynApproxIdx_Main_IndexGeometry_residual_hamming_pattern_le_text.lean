-- Prove2me | Theorems.hex_00.hex_e5.Thm_DynApproxIdx_Main_IndexGeometry_residual_hamming_pattern_le_text
-- name    : DynApproxIdx.Main.IndexGeometry.residual_hamming_pattern_le_text
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T23:32:03.459081+00:00
-- url     : https://prove2.me/theorems/00e503dd-022d-584e-bff2-400257c1091d
-- title:
--   Hamming residuals have patterns no longer than the text
-- statement:
--   For the two **Hamming** query kinds (`oneH`, `allH`) the residual regime is narrower than for the edit kinds. If a query of Hamming kind with pattern length $m$ and threshold $k$ meets a text of length $t$ and is *not* answered by direct enumeration, then
--
--   $$m \le t .$$
--
--   Equivalently, a Hamming residual pattern always fits inside the text, so a handler that stores the pattern needs at most $|T|$ cells for it. The contrast with the edit kinds is what matters: there a residual pattern can exceed the text by up to $k$ letters, so the window budget has to be the largest of the two, $|T| + k + 1$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The direct-versus-indexed query split of the fixed-scale machine.

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main

namespace DynApproxIdx.Main.IndexGeometry

theorem residual_hamming_pattern_le_text (k t m : ℕ) (κ : QKind) (hκ : κ = .oneH ∨ κ = .allH)
    (h : directCount k t m κ = none) : m ≤ t := by sorry

end DynApproxIdx.Main.IndexGeometry
