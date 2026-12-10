-- Prove2me | Theorems.hex_2a.hex_ff.Thm_OptCompact_loose_compaction
-- name    : OptCompact.loose_compaction
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:11.800798+00:00
-- url     : https://prove2.me/theorems/2aff735c-b150-5c4f-94b3-a0059044a3a9
-- title:
--   Theorem 5.19: loose compaction in linear time ($\ell=2^{38}$)
-- statement:
--   Let $\ell=2^{38}$, let $w,s,n\in\mathbb N$ with $s\ge1$ and $n<2^w$, and let $\mathrm{mark}$ map words to $\{0,1\}$. Then there is a deterministic oblivious circuit $c$ whose gates touch at most $8$ cells each, with
--   $$\mathrm{cost}(c)\le 2^{500}\cdot s\cdot n,$$
--   such that for every array $x$ of $n$ records of $s$ words stored from address $0$ with at most $n/\ell$ marked records, the first $\lceil n/2\rceil$ records of the final memory contain exactly the marked records of $x$, with multiplicity; every other record among them is unmarked.
--
--   This is Theorem 5.19 of OptORAMa (loose compaction) with an explicit constant. It is the subroutine that halves the problem size in the SwapMisplaced recursion.
--
--   **Formalization Note** The unmarked output records are unconstrained (they need not come from $x$).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Section 5.2.3, Algorithm 5.18, Theorem 5.19

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact

namespace OptCompact

open OblivCircuit

/-- **Theorem 5.19 (loose compaction), explicit.** Let `ℓ = 2^38`. For all word sizes `w`,
record sizes `s ≥ 1`, array lengths `n < 2^w` and marks (a function of the header word), there
is a deterministic oblivious circuit with gates touching at most `8` cells, of cost at most
`2^500 · s · n`, such that for every array `x` of `n` records with at most `n / 2^38` marked
records, the first `⌈n/2⌉` records of the final memory contain exactly the marked records of
`x` (with multiplicity), all other records there being unmarked. -/
theorem loose_compaction (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 500 * s * n ∧
      ∀ (x : Fin n → Rec w s), countMarked (fun r => mark (header hs r)) x * 2 ^ 38 ≤ n →
        ∀ t : c.Tape,
          IsLooseCompaction (fun r => mark (header hs r)) x
            (readRecs w s ((n + 1) / 2) 0 (c.run t (loadRecs x))) := by
  sorry

end OptCompact
