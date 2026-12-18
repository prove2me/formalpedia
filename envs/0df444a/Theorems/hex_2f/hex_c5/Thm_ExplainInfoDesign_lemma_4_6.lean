-- Prove2me | Theorems.hex_2f.hex_c5.Thm_ExplainInfoDesign_lemma_4_6
-- name    : ExplainInfoDesign.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:30.794765+00:00
-- url     : https://prove2.me/theorems/2fc5af63-b8f9-550f-8267-69ae24dea0e0
-- title:
--   Lemma 4.6 — uniform prior: every K-convex-partitional policy has a K-rectangular policy with ⌊K/(1+4^m)⌋/(K 2^m (3^m−1)(m+1)^m) of its utility
-- statement:
--   **Lemma 4.6.** For any instance $\mathcal I=(F,u)$ with uniform prior $F$ over $[0,1]^m$, for any $K$-convex partitional information policy $\pi^{\mathrm{convex}}$, there exists a $K$-rectangular information policy $\pi^{\mathrm{rect}}$ satisfying
--   $$\frac{U(\pi^{\mathrm{rect}})}{U(\pi^{\mathrm{convex}})}\ge\frac{\lfloor K/(1+4^m)\rfloor}{K2^m(3^m-1)(m+1)^m}.$$
--   Formally, $m\ge1$, $u$ upper semicontinuous with values in $[0,1]$, and $U(\pi^{\mathrm{rect}})\ge c\cdot U(\pi^{\mathrm{convex}})$ with that constant $c$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - reading: K convex subsets with non-overlapping interiors, revealing which subset contains the state → at most K convex parts covering [0,1]^m with pairwise disjoint interiors; states in the interior of a part get its signal, boundary states may randomize among the parts containing them; reason: Figure 3b allows randomization on partition boundaries; under a continuous prior the boundaries are null (footnote 6)
--   - encoding: the ratio U(π^rect)/U(π^convex) ≥ c → U(π^rect) ≥ c · U(π^convex); reason: U(π^convex) can be 0
--   - encoding: ⌊K/(1+4^m)⌋ → natural-number division K / (1 + 4^m); reason: the floor of the quotient
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 4.6, p. 22 (PDF 23); proof in Appendix C.5

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
import Definitions.hex_81.hex_6f.Def_ExplainInfoDesign_Rectangular
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 4.6** (arXiv:2508.14196v4, p. 22; proof in Appendix C.5). For any instance `I = (F, u)`
with uniform prior `F` over `[0, 1]^m` and any `K`-convex-partitional policy `π^convex`, there is
a `K`-rectangular policy `π^rect` with
`U(π^rect)/U(π^convex) ≥ ⌊K/(1 + 4^m)⌋ / (K 2^m (3^m - 1)(m + 1)^m)`.

**Formalization Note.** Stated multiplicatively (`U(π^convex)` may be `0`); `⌊·⌋` is
natural-number division. -/
theorem lemma_4_6 (m : ℕ) (hm : 1 ≤ m) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (π : Scheme (Fin m → ℝ) K) (hπ : IsConvexPartitional (cube m) π) :
    ∃ πr : Scheme (Fin m → ℝ) K, IsRectangular πr ∧
      ((K / (1 + 4 ^ m) : ℕ) : ℝ) / ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ m) *
          expUtil (unifCube m) u π ≤ expUtil (unifCube m) u πr := by sorry

end ExplainInfoDesign
