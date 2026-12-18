-- Prove2me | Theorems.hex_3e.hex_74.Thm_LocalDecodersFT_corollary_3_12
-- name    : LocalDecodersFT.corollary_3_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:36.408233+00:00
-- url     : https://prove2.me/theorems/3e7481a1-d725-5c29-8506-f1da5f15ef99
-- title:
--   Corollary 3.12 — if $N_{k_L}=\emptyset$ the decoder succeeds
-- statement:
--   Assume the standing assumptions of Section 3.2. Let $d_X$ be the logical diameter, and let $k_L$ be the largest integer with $2\lambda w_j<d_X$ for all $j<k_L$ (Definition 3.11). If $N_{k_L}=\emptyset$, so that every cluster of the decomposition of $N$ has level $k<k_L$, then the decoder succeeds: the residual error $\Delta\zeta+N$ is an $X$-type stabilizer.
--
--   This is the deterministic step behind the threshold theorem: failure requires a cluster of level at least $k_L$.
--
--   **Formalization Note (standing assumption)** As in the paper (Section 3.2, p. 25), the erosion properties are assumed for every initial configuration on the finite torus. The paper calls this a simplification, since on a finite system they can fail for clusters large enough to cause a logical error, so a concrete decoder may not satisfy these hypotheses on small tori.
--
--   Differences from the source:
--   - encoding: N_{k_L} = ∅ with k_L an integer → N_k = ∅ for every integer k ≥ k_L, with k_L ∈ ℕ ∪ {∞} (k_L = ∞ when 2λw_j < d_X for all j); reason: the N_k decrease, so for finite k_L this is N_{k_L} = ∅; the infinite case (no admissible largest k) is vacuous
--   - reading: "cellular-automaton decoder" (assumptions of Section 2.1) → IsCADecoder: the rule depends only on a neighbourhood containing the site, the clock increments, defect-gated flips and syndrome consistency along trajectories, message output and flips independent of correction channels, trivial messages stay trivial; reason: these are the Section 2.1 axioms; the site belonging to its own neighbourhood is what makes "trivial messages remain trivial" and the clock rule meaningful
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Corollary 3.12, p. 26

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

namespace LocalDecodersFT

/-- Corollary 3.12 (arXiv:2609.11457v2, p. 26). Under the standing assumptions of Section 3.2,
with `d_X` the logical diameter and `k_L` the cutoff level of Definition 3.11 (computed with the
cluster-erosion constant `λ`): if `N_{k_L} = ∅`, i.e. every cluster of the decomposition of `N`
has level `k < k_L`, then the decoder succeeds — the residual error `Δζ + N` after decoding is an
`X`-type stabilizer. -/
theorem corollary_3_12 {D ne nm q L : ℕ} [NeZero L] (A : CARule D ne nm q)
    (hA : IsCADecoder A L) (a b lam mu : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlam : 1 ≤ lam)
    (hmu : 1 ≤ mu) (hdef : A.DefectErosionWith L a) (hmsg : A.MessageErosionWith L b)
    (hcl : A.ClusterErosionWith L lam) (hdec : A.ClusterDecouplingWith L mu)
    (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (N : Finset (Qb D L ne))
    (hN : ∀ k : ℕ, cutoffLevel lam β n (A.code.dX (L := L)) ≤ (k : ℕ∞) →
      levelSet qdist β γ n N k = ∅) :
    A.netCorr L (indicator N) + indicator N ∈ A.code.xStab := by sorry

end LocalDecodersFT
