-- Prove2me | Theorems.hex_2f.hex_8c.Thm_BourgainUnion_Euclidean_Route_finite_extension
-- name    : BourgainUnion.Euclidean.Route.finite_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:14.759806+00:00
-- url     : https://prove2.me/theorems/2f8c7905-bca9-4fd5-880c-b387aa5772aa
-- title:
--   Extension constant of a Euclidean cover member is at most $k^{1.128}$ (Lemma 1.5)
-- statement:
--   Let $X$ be a finite pseudometric space covered by sets $U_1,\dots,U_k$ ($k\ge1$), each Euclidean. Then for every nonempty member $U_i$, every map $f$ that is $1$-Lipschitz on $U_i$ has an extension $F:X\to\ell_2$, agreeing with $f$ on $U_i$, with
--   $$\|F(x)-F(y)\|\le k^{141/125}\,d(x,y)\qquad(x,y\in X).$$
--
--   This is the Euclidean case of Lemma 1.5 ($e_{\max}=O(k^{1.128})$), obtained as in Section 4.9: partition the complement of $U_i$ into at most $k-1$ Euclidean sets, use Lemma 4.7 with $t=1+\eta$, $s=1+\eta/2$ for $\eta=1.128>\eta_0$ (these satisfy (15)), and average over the set added last (Lemma 4.8), giving the factor $\prod_{r=1}^{k-1}(1+\eta/r)\le k^{\eta}$.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Lemma 1.5, p. 3; proof in Section 4.9, p. 22, using Lemmas 4.7, 4.8 and Section 4.6

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- Lemma 1.5 (Euclidean case) with the exponent `141/125`: on a finite space covered by `k`
Euclidean sets, every `1`-Lipschitz map on a member extends with Lipschitz constant `k^(141/125)`. -/
theorem finite_extension (X : Type*) [PseudoMetricSpace X] [Fintype X] (k : ℕ) (hk : 1 ≤ k)
    (U : Fin k → Set X) (hU : Covers U) (hE : ∀ i, IsEuclidean (U i))
    (i : Fin k) (hi : (U i).Nonempty) (f : X → H2) (hf : LipOn 1 f (U i)) :
    ∃ F : X → H2, Set.EqOn F f (U i) ∧ LipOn ((k:ℝ) ^ (141/125 : ℝ)) F Set.univ := by sorry

end BourgainUnion.Euclidean.Route
