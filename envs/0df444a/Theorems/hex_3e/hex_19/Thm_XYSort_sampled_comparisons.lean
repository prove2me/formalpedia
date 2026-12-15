-- Prove2me | Theorems.hex_3e.hex_19.Thm_XYSort_sampled_comparisons
-- name    : XYSort.sampled_comparisons
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:05:58.744072+00:00
-- url     : https://prove2.me/theorems/3e191dd6-7c79-518d-9876-0b536ec12642
-- title:
--   Approximate order from sampled comparisons for $X+Y$ (Claim 3.2)
-- statement:
--   Fix a positive integer $p$. For sufficiently large $n$ put $N=n^2$, $L=\lceil\log_2(2n)\rceil^2$, $s=\lfloor(N+1)/L^4\rfloor$ and $b=\lceil\log_2 s\rceil$. Given any real lists $X,Y$ of length $n$, take a uniform $s$-subset of cells and order it by the real sums. Break all ties by row, then column.
--
--   Independently at each position choose a uniform scale $j$ from $0,\ldots,b$ and a uniform offset from $1,\ldots,2^j$. Compare to the cell that many positions ahead, omitting overshoots. For integer lists $A,B$ let $v$ count the comparisons reversed by their sums, using the same tie rule. Let $\Delta$ be the minimum number of cells whose deletion makes the two orders agree on the remaining cells.
--
--   With probability at least $1-n^{-9}$, simultaneously for every such $A,B$,
--
--   $$v^p n\le N^p\quad\Longrightarrow\quad\Delta\le\left\lfloor N/L^{10}\right\rfloor.$$
--
--   Thus $p=2000$ supplies the comparison tolerance used in the paper, even for a model chosen after observing the sample and comparisons.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 5–6, Section 3.2, Claim 3.2. Real input sums and integer model sums use lexicographic tie breaking. Taking p = 2000 gives the N/√H threshold for H = n^(1/1000). The proof counts orders by row and column sums of ranks.

import Definitions.hex_20.hex_9f.Def_XYMatching
import Mathlib.Data.Real.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Filter.AtTopBot.Basic

open XYSort Finset Filter

theorem XYSort.sampled_comparisons (p : ℕ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      let L := (Nat.clog 2 (2*n))^2
      let s := (n^2+1)/L^4
      let b := Nat.clog 2 s
      let samples := (univ : Finset (Cell n)).powersetCard s
      let draws := (univ : Finset (Fin s → Fin (b+1) × Fin (2^b)))
      samples.Nonempty ∧ ∀ X Y : Fin n → ℝ,
        let realKey := fun u : Cell n => toLex (X u.1 + Y u.2, toLex u)
        ∃ E : Finset (Cell n) → Fin s → Cell n,
          (∀ S ∈ samples, StrictMono (realKey ∘ E S) ∧ ∀ v, v ∈ S ↔ ∃ i, E S i = v) ∧
          ∃ bad ⊆ samples ×ˢ draws,
            (bad.card : ℝ) / (samples ×ˢ draws).card ≤ 1/(n:ℝ)^9 ∧
            ∀ S ∈ samples, ∀ draw, (S,draw) ∉ bad → ∀ A B : Fin n → ℤ,
              let intKey := fun u : Cell n => toLex (A u.1 + B u.2, toLex u)
              let wrong := univ.filter fun i : Fin s =>
                let j := i.val + (draw i).2.val % (2^(draw i).1.val) + 1
                if hj : j < s then decide (intKey (E S ⟨j,hj⟩) < intKey (E S i)) else false
              wrong.card^p * n ≤ (n^2)^p →
                ∃ D : Finset (Cell n), D.card ≤ n^2/L^10 ∧
                  ∀ u ∉ D, ∀ v ∉ D, (realKey u < realKey v ↔ intKey u < intKey v) := by sorry
