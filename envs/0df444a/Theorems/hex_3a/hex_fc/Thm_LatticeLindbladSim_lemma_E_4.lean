-- Prove2me | Theorems.hex_3a.hex_fc.Thm_LatticeLindbladSim_lemma_E_4
-- name    : LatticeLindbladSim.lemma_E_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:03.545963+00:00
-- url     : https://prove2.me/theorems/3afcb49c-2cec-528a-a825-d3721b8a04a7
-- title:
--   Lemma E.4 — lexicographic ranking of k-subsets is a bijection onto [1 : C(M,k)], computable in poly(k, log M)
-- statement:
--   (i) For $M\ge1$ and $1\le k\le M$, the rank $r_{i_1\dots i_k}$ of Definition E.3 ($r_i=i$, $r_{i_1\dots i_k}=r_{i_1\dots i_{k-1}}+\sum_{j=k}^{i_k-1}\binom{j-1}{k-1}$) maps the increasing tuples $i_1<\dots<i_k$ in $[1:M]$ bijectively onto $[1:\binom Mk]$. (ii) Both the map and its inverse are computable in time and space polynomial in $k$ and $\log M$: there are functions on bit strings, computed by Mathlib Turing machines (`TM2ComputableInPolyTime`) in time polynomial in the input length, mapping the binary encoding of $(M,i_1,\dots,i_k)$ to that of the rank and the encoding of $(M,r)$ followed by $k$ in unary ($k$ zeros) to that of the tuple.
--
--   Differences from the source:
--   - reading: 'computed in space O(poly(k, log M)) and time O(poly(k, log M))' → Mathlib Turing.TM2ComputableInPolyTime on a self-delimiting binary encoding (encList, length Θ(k log M)) of the input (M, i_1, …, i_k), resp. (M, r) followed by k in unary (k zeros); reason: both input lengths lie between k and O(k log M), so polynomial time in them is poly(k, log M) (k in unary matters for the inverse, whose output has k entries); space is bounded by time plus input length
--   - encoding: tuples (i_1, …, i_k) and the range [1 : C(M,k)] → lists with List.Pairwise (· < ·) and entries in [1, M]; Set.BijOn rankE3 onto Set.Icc 1 (M.choose k); reason: same objects
-- source:
--   arXiv:2609.36203v1, Lemma E.4, p. 47

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

namespace LatticeLindbladSim

/-- **Lemma E.4** (arXiv:2609.36203v1, p. 47), lexicographic ranking. For `M ≥ 1` and
`1 ≤ k ≤ M`, the rank `r_{i_1 … i_k}` of Definition E.3 maps the increasing `k`-tuples
`i_1 < ⋯ < i_k` of `[1 : M]` bijectively onto `[1 : C(M, k)]`; and both the map and its inverse are
computable in time (hence space) polynomial in `k` and `log M`: some Turing machines (Mathlib's
`TM2ComputableInPolyTime`, polynomial in the length of the binary input) map the encoding of
`(M, i_1, …, i_k)` to the encoding of the rank, and the encoding of `(M, r)` followed by `k` in unary
(`k` zeros, so that the input length is at least `k`, as for the tuple) to the encoding of the tuple. -/
theorem lemma_E_4 :
    (∀ M k : ℕ, 1 ≤ M → 1 ≤ k → k ≤ M →
      Set.BijOn rankE3 {l : List ℕ | l.length = k ∧ l.Pairwise (· < ·) ∧ ∀ i ∈ l, 1 ≤ i ∧ i ≤ M}
        (Set.Icc 1 (M.choose k))) ∧
    ∃ Frank Funrank : List Bool → List Bool,
      (∀ (M k : ℕ) (l : List ℕ), 1 ≤ M → 1 ≤ k → k ≤ M → l.length = k → l.Pairwise (· < ·) →
        (∀ i ∈ l, 1 ≤ i ∧ i ≤ M) →
        Frank (encList (M :: l)) = encList [rankE3 l] ∧
        Funrank (encList (M :: rankE3 l :: List.replicate k 0)) = encList l) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id Frank) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id Funrank) := by sorry

end LatticeLindbladSim
