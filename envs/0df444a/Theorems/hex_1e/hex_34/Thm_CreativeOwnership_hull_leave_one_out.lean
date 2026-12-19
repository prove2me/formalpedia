-- Prove2me | Theorems.hex_1e.hex_34.Thm_CreativeOwnership_hull_leave_one_out
-- name    : CreativeOwnership.hull_leave_one_out
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:23:22.008501+00:00
-- url     : https://prove2.me/theorems/1e34be6c-887e-5c2f-b371-dd5b9c9d56bb
-- title:
--   Leave-one-out stability of $\operatorname{conv}(C_n)$: $(1-\delta)K_n\subseteq\operatorname{conv}(C_n\setminus\{c\})$ eventually
-- statement:
--   This is the geometric core of the proof of Theorem 1.
--
--   Let $d\ge 1$ and let $X_1,X_2,\dots$ be i.i.d. random vectors of $\mathbb R^d$ whose common law has a strictly positive density and uniform light tails (Definition 6). Write $C_n=\{X_1,\dots,X_n\}$ for the random corpus and $K_n=\operatorname{conv}(C_n)$ for its convex hull. Fix $\delta\in(0,1)$. Then almost surely there is $N$ such that for every $n\ge N$:
--
--   1. the origin lies in $K_n$;
--   2. $K_n$ has positive Lebesgue measure, $\mathrm{Vol}(K_n)>0$;
--   3. removing any single creation shrinks the hull by at most the factor $1-\delta$:
--   $$
--   (1-\delta)\,K_n\subseteq\operatorname{conv}\bigl(C_n\setminus\{c\}\bigr)\qquad\text{for every } c\in C_n .
--   $$
--
--   Combined with convex-valuedness and uniform lower semicontinuity of a generator $g$, item 3 gives $g((1-\delta)C_n)\subseteq p_g(C_n)\subseteq g(C_n)$, which is how Theorem 1 and Corollary 3 bound the permissible ratio from below.
--
--   **Formalization Note** The paper's $X_1,X_2,\dots$ are `X 0, X 1, …`, and `corpus X n ω` is $C_n$. The dilation $(1-\delta)K_n$ is the pointwise scalar multiple about the origin. "For all large $n$" is `∀ᶠ n in atTop`.
-- source:
--   Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1, Appendix F (Proof of Theorem 1), pp. 34-35: the display (1-δ)conv(C_n) ⊆ conv(C_n \ X_j) for all large n and all j, together with '0 ∈ conv(C_n) for large n' and 'vol(g(C_n)) > 0 for large n' (p. 35).

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio

open MeasureTheory Filter Topology
open scoped Pointwise

namespace CreativeOwnership

/-- Leave-one-out stability of the convex hull (arXiv:2602.12270v1, Appendix F, pp. 34–35). Let
`d ≥ 1` and let `X 0, X 1, …` be the creative process of §4 with uniform light tails, and
`K_n = conv(C_n)`. For every `δ ∈ (0, 1)`, almost surely, for all large `n`: `0 ∈ K_n`,
`Vol(K_n) > 0`, and `(1 - δ) K_n ⊆ conv(C_n \ {c})` for every `c ∈ C_n`. -/
theorem hull_leave_one_out {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (0 : Creation d) ∈ convexHull ℝ (corpus X n ω) ∧
      0 < volume (convexHull ℝ (corpus X n ω)) ∧
      ∀ c ∈ corpus X n ω, (1 - δ) • convexHull ℝ (corpus X n ω) ⊆
        convexHull ℝ (corpus X n ω \ {c}) := by sorry

end CreativeOwnership
