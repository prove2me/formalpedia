-- Prove2me | Theorems.hex_30.hex_14.Thm_DynApproxIdx_Main_IndexGeometry_residual_query_geometry
-- name    : DynApproxIdx.Main.IndexGeometry.residual_query_geometry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T23:28:51.103379+00:00
-- url     : https://prove2.me/theorems/3014cdbd-adf1-5e37-b7b5-4b0d0460e7b8
-- title:
--   Residual patterns are longer than $k$ and at most $|T| + k$
-- statement:
--   In a dynamic approximate text index with error threshold $k$, an operation is answered
--   either by a *direct* enumeration of candidate positions or by an *indexed* search of the pattern in
--   the text. The function $\mathsf{directCount}$ decides which: it returns the number of answers when
--   the direct enumeration applies, and it returns nothing precisely in the **residual** case.
--
--   This theorem describes the residual case exactly. If $t$ is the current text length, $m$ the pattern
--   length and $\kappa$ the query kind, then
--
--   $$\mathsf{directCount}\ k\ t\ m\ \kappa = \varnothing \quad\Longrightarrow\quad k < m \ \wedge\ m \le t + k .$$
--
--   The first inequality says that a residual pattern is always longer than the threshold $k$ — shorter
--   patterns are always enumerated directly. The second is the interesting one: for the *edit* kinds
--   (`oneE`, `allE`) a residual pattern may be **longer than the text**, by as much as $k$ letters, a
--   regime the Hamming kinds (`oneH`, `allH`) cannot reach.
--
--   The consequence is quantitative. A query handler that reserves arena room for a stored pattern must
--   reserve $|T| + k + 1$ cells, not $|T| + 1$; a window budget of $\mathsf{maxLen} + 1$ is one cell too
--   small, and a window budget of $\mathsf{maxLen} + k + 1$ covers every residual query of every kind.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Direct-versus-indexed query split of the fixed-scale machine.

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main

namespace DynApproxIdx.Main.IndexGeometry

theorem residual_query_geometry (k t m : ℕ) (κ : QKind) (h : directCount k t m κ = none) :
    k < m ∧ m ≤ t + k := by sorry

end DynApproxIdx.Main.IndexGeometry
