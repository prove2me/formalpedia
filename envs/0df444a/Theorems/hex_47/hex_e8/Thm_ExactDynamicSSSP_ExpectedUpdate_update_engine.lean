-- Prove2me | Theorems.hex_47.hex_e8.Thm_ExactDynamicSSSP_ExpectedUpdate_update_engine
-- name    : ExactDynamicSSSP.ExpectedUpdate.update_engine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:16:43.248249+00:00
-- url     : https://prove2.me/theorems/47e8e148-d691-529c-8b00-acc4fa2e0371
-- title:
--   Work, affected region and scanned arcs of a single update
-- statement:
--   Let a reachable state of the data structure for $(G,s)$ receive one update request concerning the arc $e=u\to v$, and let $T$ be its actual work, $n'$ the number of processed vertices and $m'$ the number of distinct scanned arcs. For a tree arc $e$ of a shortest-path tree, write $q(e)=|V(SPT_v)|$, $f^{+}(e)=\sum_{x\in V(SPT_v)}D^{+}_x$ and $f^{-}(e)=\sum_{x\in V(SPT_v)}D^{-}_x$, all zero for a non-tree arc.
--
--   **Claim.** There is an absolute constant $K$ such that:
--
--   1. $$T\le K\big(1+m'+n'\log(2+n')\big);$$
--   2. if Algorithm 1 runs (an insertion of an absent arc, or a weight change to a weight not larger than the old one), the new graph is the updated graph $G'$, the processed vertices are exactly those whose distance strictly decreases, and $n'\le q(e)$, $m'\le f^{+}(e)$, evaluated in $G'$ with the final shortest-path tree;
--   3. if Algorithm 3 runs (a deletion or a strict weight increase), the new graph is $G'$ and $n'\le q(e)$, $m'\le f^{+}(e)+f^{-}(e)$, evaluated in the old graph $G$ with the old shortest-path tree.
--
--   Item 1 is equation (3); items 2 and 3 are the pointwise reduction of the update work to subtree quantities used in Lemma 6.3.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §5 eq. (3) p. 7 and the pointwise reduction in the proof of Lemma 6.3, p. 9

import Mathlib
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- One update applied to a reachable state: (1) the actual work is `O(1 + m' + n' log(2 + n'))`
(eq. (3)); (2) when Algorithm 1 runs (an insertion, or a weight change to a weight not larger than
the old one) the processed vertices are exactly the vertices whose distance strictly decreases,
they lie in the final subtree of the head `v` below the updated arc, and the scanned arcs are
out-arcs of that subtree; (3) when Algorithm 3 runs (a deletion or a strict weight increase) the
processed vertices lie in the old subtree below the updated arc (none if it is not a tree arc) and
the scanned arcs are incident to it. -/
theorem update_engine :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (G : WDigraph n) (s : Fin n) (ds : DS n),
      IsReachableState G s ds → ∀ upd : Update n,
        ((applyUpdate ds upd).cost : ℝ) ≤
          K * (1 + ((applyUpdate ds upd).scanned.card : ℝ) +
            ((applyUpdate ds upd).processed.card : ℝ) *
              Real.log (2 + ((applyUpdate ds upd).processed.card : ℝ))) ∧
        (((∃ u v w, upd = .insert u v w ∧ u ≠ v ∧ G.wt u v = none) ∨
            (∃ u v w w0, upd = .reweight u v w ∧ G.wt u v = some w0 ∧ w ≤ w0)) →
          (applyUpdate ds upd).ds.graph = upd.applyTo G ∧
          (applyUpdate ds upd).processed =
            Finset.univ.filter (fun x => (upd.applyTo G).dist s x < G.dist s x) ∧
          (applyUpdate ds upd).processed.card ≤
            subtreeSize s (applyUpdate ds upd).ds.par upd.arc ∧
          (applyUpdate ds upd).scanned.card ≤
            subtreeOut (upd.applyTo G) s (applyUpdate ds upd).ds.par upd.arc) ∧
        (((∃ u v, upd = .delete u v ∧ (G.wt u v).isSome) ∨
            (∃ u v w w0, upd = .reweight u v w ∧ G.wt u v = some w0 ∧ w0 < w)) →
          (applyUpdate ds upd).ds.graph = upd.applyTo G ∧
          (applyUpdate ds upd).processed.card ≤ subtreeSize s ds.par upd.arc ∧
          (applyUpdate ds upd).scanned.card ≤
            subtreeOut G s ds.par upd.arc + subtreeIn G s ds.par upd.arc) := by
  sorry

end ExactDynamicSSSP.ExpectedUpdate
