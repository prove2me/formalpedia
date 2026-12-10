-- Prove2me | Theorems.hex_03.hex_e4.Thm_OptCompact_distribution
-- name    : OptCompact.distribution
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:14.011369+00:00
-- url     : https://prove2.me/theorems/03e44947-2434-55dc-a907-f27889dc896b
-- title:
--   Theorem 5.21: deterministic linear-cost oblivious distribution
-- statement:
--   Let $w,s,n\in\mathbb N$ with $s\ge1$ and $n<2^w$, and let $\mathrm{mark}$ map words to $\{0,1\}$. Then there is a deterministic oblivious circuit $c$ whose gates touch at most $8$ cells each, with
--   $$\mathrm{cost}(c)\le 2^{1000}\cdot s\cdot n,$$
--   and a map $\sigma$ from pairs (mark vector, bit vector) to permutations of $\{0,\dots,n-1\}$, with the following property. Let $x$ be an array of $n$ records of $s$ words stored from address $0$, followed by a bit array $A\in\{0,1\}^n$ at addresses $sn,\dots,sn+n-1$, such that the number of ones in $A$ equals the number of marked records of $x$. Then the first $n$ records of the final memory are $y=x\circ\sigma(\mathrm{marks}(x),A)$, and $y_i$ is marked if and only if $A_i=1$, for every $i$.
--
--   This is Theorem 5.21 of OptORAMa (oblivious distribution) with an explicit constant, stated for records of $s$ words. It routes the marked records to the positions prescribed by $A$.
--
--   **Formalization Note** Bits are stored as the words $1$ and $0$; the routing depends only on the marks and on $A$.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Section 5.3, Algorithm 5.20, Theorem 5.21

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact

namespace OptCompact

open OblivCircuit

/-- **Theorem 5.21 (oblivious distribution), explicit.** For all word sizes `w`, record sizes
`s ≥ 1`, lengths `n < 2^w` and marks (a function of the header word), there is a deterministic
oblivious circuit with gates touching at most `8` cells, of cost at most `2^1000 · s · n`, such
that for every array `x` of `n` records and every bit array `A` (stored after the records) with
as many `true` entries as `x` has marked records, the output is a rearrangement of `x` whose
`i`-th record is marked exactly when `A i = true`. The routing depends only on the mark vector and `A`: the output is
`x ∘ σ(marks of x, A)`. -/theorem distribution (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (A : Fin n → Bool),
        countMarked (fun r => mark (header hs r)) x = (Finset.univ.filter fun i => A i = true).card →
        ∀ t : c.Tape,
          readRecs w s n 0 (c.run t (loadRecsBits x A))
              = x ∘ σ (fun i => mark (header hs (x i))) A ∧
          IsDistribution (fun r => mark (header hs r)) x A
            (readRecs w s n 0 (c.run t (loadRecsBits x A))) := by
  sorry

end OptCompact
