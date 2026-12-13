-- Prove2me | Theorems.hex_01.hex_ae.Thm_Barbosa2026PropO_control_example
-- name    : Barbosa2026PropO.control_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:59.638499+00:00
-- url     : https://prove2.me/theorems/01ae6e30-2e3b-576b-8c10-e9a2895666a3
-- title:
--   Section 5.3: a critical 6-vertex example with 10 diedges
-- statement:
--   The 3-digraph (1,2,3), (1,2,4), (3,4,2), (4,3,5), (4,5,6), (5,3,2), (2,6,5), (2,5,4), (5,2,1), (6,2,1) on 6 vertices is critical and has 10 diedges.
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Section 5.3

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib

namespace Barbosa2026PropO

open Finset

theorem control_example : IsCritical 3 (Finset.univ : Finset (Fin 6)) controlDigraph ∧
    controlDigraph.card = 10 := by
  sorry

end Barbosa2026PropO
