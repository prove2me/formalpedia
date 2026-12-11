-- Prove2me | Theorems.hex_3d.hex_be.Thm_BassanSimonSkermanSpiro2026_leaf_mem_of_optimal
-- name    : BassanSimonSkermanSpiro2026.leaf_mem_of_optimal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:38:17.776165+00:00
-- url     : https://prove2.me/theorems/3dbe14ec-69b9-54fe-8d42-b50f04fa3a2b
-- title:
--   Lemma 2.2: optimal sets keep their leaves
-- statement:
--   If G has no isolated vertices and is not a star, S is a nonempty proper set attaining h_G, and u is a leaf whose neighbour v lies in S, then u lies in S.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Lemma 2.2

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem leaf_mem_of_optimal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (hstar : ¬ IsStar G) (S : Finset V)
    (hS : S ∈ properSets V) (hopt : condSet G S = conductance G) (u v : V)
    (hu : G.degree u = 1) (huv : G.Adj u v) (hv : v ∈ S) : u ∈ S := by sorry

end BassanSimonSkermanSpiro2026
