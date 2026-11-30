-- Prove2me | Theorems.hex_15.hex_18.Thm_CountingLinExt33_lemma_3
-- name    : CountingLinExt33.lemma_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:16:26.160986+00:00
-- url     : https://prove2.me/theorems/1518bf40-dbe2-4099-977f-637e35c79ac3
-- title:
--   Lemma 3 — a maximum antichain and a partition into $|B|$ chains in polynomial time
-- statement:
--   In polynomial time, one can find a maximum antichain $B$ of $P$ and a partition of $V$ into $|B|$ chains.
--
--   **Formalization Note** One program and constants $c,d$: on every valid encoding of an $n$-element poset it runs within $c(n+1)^d$ and returns the indicator list of a maximum antichain $B$ followed by a list of labels $\mathrm{ch}(0),\dots,\mathrm{ch}(n-1)<|B|$ such that any two distinct elements with the same label are comparable. The label classes are the chains; since $B$ is a maximum antichain, each of the $|B|$ labels is used.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), Lemma 3, p. 3 (Dilworth's chain–antichain decomposition)

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

open CountingLinExt33.Main MinrankTW

namespace CountingLinExt33

theorem lemma_3 :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a →
        RunsWithin prog (encodeOrder a) (polyBound c d n)
          (fun mem => ∃ (B : Finset (Fin n)) (ch : Fin n → ℕ),
            OutputIs mem (indicator B ++ tabulate ch) ∧
            IsMaximumAntichain P B ∧
            (∀ i, ch i < B.card) ∧
            ∀ i j, ch i = ch j → i ≠ j → P.lt i j ∨ P.lt j i) := by sorry

end CountingLinExt33
