-- Prove2me | Theorems.hex_17.hex_ce.Thm_GalazkaWdowicka2026_forest
-- name    : GalazkaWdowicka2026.forest
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T13:00:46.240082+00:00
-- url     : https://prove2.me/theorems/17ce0af4-3d2d-5966-9381-35c1dbe4b12c
-- title:
--   Corollary 3.2: forests with one leaf per vertex
-- statement:
--   For every forest $T$ on $n\ge1$ vertices, $\mathrm{cer}(G(T))=2n-\mathrm{pc}(T)$, where $G(T)$ uses one leaf per vertex and $\mathrm{pc}(T)$ is the minimum number of vertex-disjoint paths (single vertices allowed) covering $V(T)$.
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 3, Corollary 3.2

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

theorem forest {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsAcyclic) (hn : 1 ≤ Fintype.card V) :
    cerNum (corona T (fun _ => 1)) = 2 * Fintype.card V - pathCoverNum T := by sorry

end GalazkaWdowicka2026
