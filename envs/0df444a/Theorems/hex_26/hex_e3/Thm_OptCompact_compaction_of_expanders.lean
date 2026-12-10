-- Prove2me | Theorems.hex_26.hex_e3.Thm_OptCompact_compaction_of_expanders
-- name    : OptCompact.compaction_of_expanders
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:17.505873+00:00
-- url     : https://prove2.me/theorems/26e3e830-256b-520e-ae46-d01b3fe09b8f
-- title:
--   Tight compaction from any expander family (Sections 5.1–5.2)
-- statement:
--   Let $d\ge1$ and suppose that for every $j\in\mathbb N$ there is a $d$-regular bipartite multigraph on $2^j+2^j$ vertices satisfying the mixing inequality with $\varepsilon=2^{-20}$. Then for all $w,s,n\in\mathbb N$ with $s\ge1$, $n<2^w$, and every $\mathrm{mark}$ from words to $\{0,1\}$, there is a deterministic oblivious circuit $c$ whose gates touch at most $8$ cells each, with
--   $$\mathrm{cost}(c)\le 2^{30}\cdot d^2\cdot s\cdot n,$$
--   and a map $\sigma$ from mark vectors to permutations, such that for every array $x$ of $n$ records stored from address $0$ the first $n$ output records are $y=x\circ\sigma(\mathrm{marks}(x))$ and all marked entries of $y$ precede all unmarked ones.
--
--   This is the reduction of Sections 5.1–5.2 of OptORAMa (TightCompaction via SwapMisplaced, LooseSwapMisplaced and LooseCompaction) with the dependence on the expander degree made explicit; $\varepsilon=2^{-20}$ is the paper's $1/(2\sqrt\ell)$ for $\ell=2^{38}$.
--
--   **Formalization Note** The hypothesis $d\ge1$ excludes the empty graph, which satisfies the mixing inequality vacuously.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Sections 5.1–5.2, Algorithms 5.3, 5.5, 5.6, 5.9, 5.18, Claims 5.4, 5.7

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact

namespace OptCompact

open OblivCircuit

/-- **Tight compaction from any expander family (Sections 5.1–5.2), with the dependence on the
degree.** Suppose that `d ≥ 1` and that for every `j` there is a `d`-regular bipartite multigraph on
`2^j + 2^j` vertices satisfying the mixing inequality with `ε = 2^(-20)`. Then for all word
sizes `w`, record sizes `s ≥ 1`, lengths `n < 2^w` and marks (a function of the header word),
there is a deterministic oblivious circuit with gates touching at most `8` cells, of cost at most
`2^30 · d² · s · n`, that tightly compacts every array of `n` records (marked records first). The routing is oblivious to the payload: the output is `x ∘ σ(marks of x)` for a
permutation `σ` that depends only on the mark vector. -/theorem compaction_of_expanders (d : ℕ) (hd : 0 < d)
    (hG : ∀ j : ℕ, ∃ G : BipGraph (2 ^ j) d, G.Mixing (1 / 2 ^ 20))
    (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 2 ^ 30 * d ^ 2 * s * n ∧
      ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => mark (header hs (x i))) ∧
        IsTightCompaction (fun r => mark (header hs r)) x
          (readRecs w s n 0 (c.run t (loadRecs x))) := by
  sorry

end OptCompact
