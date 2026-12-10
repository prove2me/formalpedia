-- Prove2me | Theorems.hex_22.hex_da.Thm_OptCompact_tight_compaction
-- name    : OptCompact.tight_compaction
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:18.821108+00:00
-- url     : https://prove2.me/theorems/22da7030-3d6c-542b-a9c7-0a0ae3969080
-- title:
--   Theorem 5.1 / 1.2: deterministic linear-cost oblivious tight compaction
-- statement:
--   Let $w,s,n\in\mathbb N$ with $s\ge1$ and $n<2^w$, and let $\mathrm{mark}$ map words to $\{0,1\}$; a record is marked when its header (word $0$) is. Then there is a deterministic oblivious circuit $c$ whose gates touch at most $8$ cells each, with
--   $$\mathrm{cost}(c)\le 2^{1000}\cdot s\cdot n,$$
--   and a map $\sigma$ from mark vectors to permutations of $\{0,\dots,n-1\}$, such that for every array $x$ of $n$ records of $s$ words stored from address $0$, the first $n$ records of the final memory are $y=x\circ\sigma(\mathrm{mark}(\mathrm{hdr}(x_0)),\dots,\mathrm{mark}(\mathrm{hdr}(x_{n-1})))$, and every marked entry of $y$ precedes every unmarked entry.
--
--   This is Theorem 5.1 (= Theorem 1.2) of OptORAMa, deterministic oblivious tight compaction in linear time, with an explicit constant. The routing depends only on the marks.
--
--   **Formalization Note** The cost counts memory-word accesses; local computation inside a gate is free (see the definition `OblivCircuit`).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 5.1 (= Theorem 1.2), Section 5

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact

namespace OptCompact

open OblivCircuit

/-- **Theorem 5.1 / 1.2 (linear-time deterministic oblivious tight compaction), explicit.** For
all word sizes `w`, record sizes `s ≥ 1`, array lengths `n < 2^w` and marks (a function of the
header word), there is a deterministic oblivious circuit with gates touching at most `8` cells,
of cost at most `2^1000 · s · n`, that tightly compacts every array of `n` records: the output
is a rearrangement of the input with all marked records first. The routing is oblivious to the payload: the output is `x ∘ σ(marks of x)` for a
permutation `σ` that depends only on the mark vector. -/theorem tight_compaction (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => mark (header hs (x i))) ∧
        IsTightCompaction (fun r => mark (header hs r)) x
          (readRecs w s n 0 (c.run t (loadRecs x))) := by
  sorry

end OptCompact
