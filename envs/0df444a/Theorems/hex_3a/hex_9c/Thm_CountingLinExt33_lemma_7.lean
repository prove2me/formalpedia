-- Prove2me | Theorems.hex_3a.hex_9c.Thm_CountingLinExt33_lemma_7
-- name    : CountingLinExt33.lemma_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:24:07.58614+00:00
-- url     : https://prove2.me/theorems/3a9ce761-4965-5f12-aa38-14614cac37af
-- title:
--   Lemma 7 — the star partition of $C$ in polynomial time
-- statement:
--   Given the set $C$ and map $f:C\to C$ from Lemma 6, one can partition $C$ in polynomial time into blocks $C_1,\dots,C_t$ such that each block $C_i$ induces a subgraph of $G$ containing a spanning star with $1$ to $5$ leaves (so $2\le|C_i|\le 6$).
--
--   **Formalization Note** One program and constants $c,d$: on the encoding of $G$ followed by the indicator list of $C$ and the list $f(0),\dots,f(n-1)$, for any $C$ and $f$ satisfying condition (ii) of Lemma 6, it runs within $c(n+1)^d$ and returns a labelling of the vertices whose label classes on $C$ form a star partition of $C$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), Lemma 7, p. 8 (first sentence)

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

open CountingLinExt33.Main MinrankTW

namespace CountingLinExt33

theorem lemma_7 :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (f : Fin n → Fin n),
        IsStarMap G C f →
        RunsWithin prog (encodeGraph G ++ indicator C ++ tabulate (fun v => (f v : ℕ)))
          (polyBound c d n)
          (fun mem => ∃ lab : Fin n → ℕ,
            OutputIs mem (tabulate lab) ∧ IsStarPartition G C (labelBlocks C lab)) := by sorry

end CountingLinExt33
