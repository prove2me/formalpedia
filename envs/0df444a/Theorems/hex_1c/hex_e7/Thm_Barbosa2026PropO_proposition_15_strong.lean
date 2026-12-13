-- Prove2me | Theorems.hex_1c.hex_e7.Thm_Barbosa2026PropO_proposition_15_strong
-- name    : Barbosa2026PropO.proposition_15_strong
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:12.068694+00:00
-- url     : https://prove2.me/theorems/1ce70f77-98ff-596e-b31f-6c3f76fd35e0
-- title:
--   Computer-assisted step: no 3-digraph on [7] with at most 9 diedges has Property O
-- statement:
--   No 3-digraph on 7 vertices with at most 9 diedges has Property O (the statement checked by Program B; the paper proves it by exhaustive search).
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Proposition 15, Section 5.3

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib

namespace Barbosa2026PropO

open Finset

theorem proposition_15_strong :
    ∀ E : Finset (Fin 3 → Fin 7), IsKDigraph 3 Finset.univ E → E.card ≤ 9 →
      ¬ PropO Finset.univ E := by
  sorry

end Barbosa2026PropO
