-- Prove2me | Theorems.hex_31.hex_6c.Thm_Barbosa2026PropO_proposition_11
-- name    : Barbosa2026PropO.proposition_11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:02:58.157319+00:00
-- url     : https://prove2.me/theorems/316c162a-c5ea-5602-8963-2f1ed480b178
-- title:
--   Proposition 11: a 7-vertex 3-digraph with 10 diedges and Property O
-- statement:
--   The 3-digraph on 7 vertices with diedges (1,2,3), (1,3,5), (5,3,2), (6,1,2), (3,1,6), (2,1,4), (2,4,5), (5,4,1), (4,2,7), (7,2,1) is a 3-digraph with 10 diedges and Property O.
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Proposition 11

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib

namespace Barbosa2026PropO

open Finset

theorem proposition_11 : IsKDigraph 3 (Finset.univ : Finset (Fin 7)) prop11Digraph ∧
    PropO (Finset.univ : Finset (Fin 7)) prop11Digraph ∧ prop11Digraph.card = 10 := by
  sorry

end Barbosa2026PropO
