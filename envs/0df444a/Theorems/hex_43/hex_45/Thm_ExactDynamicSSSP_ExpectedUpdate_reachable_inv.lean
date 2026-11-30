-- Prove2me | Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv
-- name    : ExactDynamicSSSP.ExpectedUpdate.reachable_inv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:16:43.440259+00:00
-- url     : https://prove2.me/theorems/43458e58-a64f-5900-87ed-e45e31adb1cd
-- title:
--   Invariant of every reachable state of the data structure
-- statement:
--   Call a state of the data structure *reachable* for a weighted digraph $G$ and source $s$ if it arises from initialization (Dijkstra from $s$) on some graph $G_0$ followed by any finite sequence of insertion, deletion and weight-change requests, and its current graph is $G$. Weights are arbitrary nonnegative reals; zero weights and ties are allowed.
--
--   **Claim.** In every reachable state:
--
--   1. the stored source is $s$;
--   2. every label is exact: $d_v=d_G(s,v)\in[0,\infty]$ for every vertex $v$;
--   3. the certified parents form a shortest-path tree of $G$ rooted at $s$;
--   4. the global heap $C_{\rm main}$ contains no handle.
--
--   This is the correctness invariant behind Lemmas 4.3 and 4.7 and the query guarantees of Theorem 6.1.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §3.2 p. 3, Lemma 4.3 p. 6, Lemma 4.7 p. 7, Appendix A pp. 14–15

import Mathlib
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Invariant of the data structure: in every state reachable from initialization by any sequence
of requests (arbitrary nonnegative real weights, zero weights and ties included), the source is
`s`, every label is the exact distance, the certified parents form a shortest-path tree, and the
global heap holds no handle. -/
theorem reachable_inv {n : ℕ} (G : WDigraph n) (s : Fin n) (ds : DS n)
    (h : IsReachableState G s ds) :
    ds.src = s ∧ (∀ v, ds.d v = G.dist s v) ∧ IsSPT G s ds.par ∧
      ∀ x, ds.heap.present x = false := by
  sorry

end ExactDynamicSSSP.ExpectedUpdate
