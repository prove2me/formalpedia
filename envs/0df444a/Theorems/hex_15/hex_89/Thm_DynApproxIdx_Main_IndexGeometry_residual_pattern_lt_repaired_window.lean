-- Prove2me | Theorems.hex_15.hex_89.Thm_DynApproxIdx_Main_IndexGeometry_residual_pattern_lt_repaired_window
-- name    : DynApproxIdx.Main.IndexGeometry.residual_pattern_lt_repaired_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T23:32:03.335747+00:00
-- url     : https://prove2.me/theorems/15896359-a4a0-537c-b6af-c0912c02504b
-- title:
--   A window of $|T| + k + 1$ covers every residual pattern
-- statement:
--   An index stores the pattern of a residual query in a fixed window of cells. If the current text length $t$ is bounded by $\mathsf{bound}$ and the query is residual, then the pattern length $m$ satisfies
--
--   $$m < \mathsf{bound} + k + 1 .$$
--
--   So a window of $\mathsf{bound} + k + 1$ cells holds every residual pattern of every query kind, at every error threshold $k$, with one cell to spare. A window of $\mathsf{bound} + 1$ is **not** enough: for the edit kinds a residual pattern may be longer than the text by as much as $k$ letters. This is the precise sense in which the window reservation of the fixed-scale index must carry the extra $k$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The direct-versus-indexed query split of the fixed-scale machine.

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main

namespace DynApproxIdx.Main.IndexGeometry

theorem residual_pattern_lt_repaired_window {k t m : ℕ} {κ : QKind} {bound : ℕ} (ht : t ≤ bound)
    (h : directCount k t m κ = none) : m < bound + k + 1 := by sorry

end DynApproxIdx.Main.IndexGeometry
