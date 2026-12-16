-- Prove2me | Theorems.hex_40.hex_35.Thm_Lu2026OA_lem_dictionary
-- name    : Lu2026OA.lem_dictionary
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:09.232641+00:00
-- url     : https://prove2.me/theorems/40354f99-6197-53a9-a0de-21705bf76c8d
-- title:
--   Lemma 3.3: the dictionary between admissible sets and difference matrices
-- statement:
--   For a finite abelian group of odd order and a set L of quadruples, the columns (x0, -x0, z - x2 - x1, z - x2 + x1) form a difference matrix with adder entries 2 x2 if and only if L is admissible.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 3.3

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_dictionary {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (L : Finset (Quad G)) :
    (IsDiffMatrix 4 (fun i (q : L) => colOf q.1 i) ∧
        IsAdder (fun i (q : L) => colOf q.1 i) (fun q => adderOf q.1)) ↔ IsAdmissible L := by
  sorry

end Lu2026OA
