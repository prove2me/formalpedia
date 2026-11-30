-- Prove2me | Theorems.hex_3a.hex_39.Thm_BourgainUnion_Euclidean_Route_direct_sum_bound
-- name    : BourgainUnion.Euclidean.Route.direct_sum_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:23:11.85605+00:00
-- url     : https://prove2.me/theorems/3a394d6c-d38e-42c4-86ec-3229f55195bd
-- title:
--   Explicit direct-sum bound for two sets (Lemma B.1, general spaces)
-- statement:
--   Let $X=A\sqcup B$ be a pseudometric space with $A,B\neq\emptyset$, let $f_A,f_B$ be isometric on $A$, respectively $B$, and let $t,s\ge1$, $0<v\le(s+1)^2$. Suppose $F_A$ extends $f_A$ with $\|F_A(b)-F_A(b')\|\le t\,d(b,b')$ and $\|F_A(a)-F_A(b)\|\le s\,d(a,b)$, and $F_B$ extends $f_B$ with $\|F_B(a)-F_B(a')\|\le t\,d(a,a')$ and $\|F_B(a)-F_B(b)\|\le s\,d(a,b)$ ($a,a'\in A$, $b,b'\in B$). Then $X$ embeds into $\ell_2$ with distortion
--   $$D=\sqrt{\max\{1+t^2+v,\;2s^2+2v\}\cdot\frac{(s+1)^2+v}{2v}} .$$
--
--   This is Lemma B.1 (stated there as a bound on $c_2(X)^2$ for finite $X$), proved with the embedding $F_A\oplus_2F_B\oplus_2\sqrt v\,d(\cdot,A)\oplus_2\sqrt v\,d(\cdot,B)$ suitably rescaled; here $X$ need not be finite.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Lemma B.1, p. 31

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- Lemma B.1 for arbitrary pseudometric spaces, as an explicit normalized embedding. -/
theorem direct_sum_bound {X : Type*} [PseudoMetricSpace X] (A B : Set X)
    (hAB : Disjoint A B) (hcov : A ∪ B = Set.univ) (hA : A.Nonempty) (hB : B.Nonempty)
    (fA fB FA FB : X → H2)
    (hisoA : ∀ x ∈ A, ∀ y ∈ A, dist (fA x) (fA y) = dist x y)
    (hisoB : ∀ x ∈ B, ∀ y ∈ B, dist (fB x) (fB y) = dist x y)
    (hextA : Set.EqOn FA fA A) (hextB : Set.EqOn FB fB B)
    (t s v : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hv : 0 < v) (hvcap : v ≤ (s+1)^2)
    (hFA : LipOn t FA B) (hFB : LipOn t FB A)
    (hcrossA : ∀ a ∈ A, ∀ b ∈ B, dist (FA a) (FA b) ≤ s * dist a b)
    (hcrossB : ∀ a ∈ A, ∀ b ∈ B, dist (FB a) (FB b) ≤ s * dist a b) :
    Embeds (X := X)
      (Real.sqrt (max (1+t^2+v) (2*s^2+2*v) * ((s+1)^2+v) / (2*v))) := by sorry

end BourgainUnion.Euclidean.Route
