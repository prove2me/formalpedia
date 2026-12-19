-- Prove2me | Theorems.hex_0b.hex_f4.Thm_DeliberationMatching_corollary_4_2
-- name    : DeliberationMatching.corollary_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:02:01.461816+00:00
-- url     : https://prove2.me/theorems/0bf4dcf9-2eca-5e20-8437-0e67d073dcf4
-- title:
--   Corollary 4.2 — with $\lambda=1/2$, $w=1$, distortion at most 4 for any number of candidates
-- statement:
--   Let $\lambda=1/2$ and $w=1$. For any finite candidate set, electorate, consistent pseudometric, deliberation-tie resolution and choice of maximum matchings, every winner $A\in\mathrm{WUS}_{1/2}$ of $f(\cdot;1)$ satisfies $SC(A)\le4\,SC(B)$ for every candidate $B$.
--
--   Differences from the source:
--   - encoding: a latent metric space containing voters and candidates as points → a pseudometric on V ⊕ C (distinct voters or candidates may be at distance 0); reason: the paper's instances co-locate voters and candidates; a metric space of points is exactly a pseudometric on the labels
--   - encoding: distortion ratio SC(winner)/SC(optimum) → SC(A) ≤ ρ·SC(B) for every candidate B; reason: division-free form of the same bound; avoids x/0 when SC(B) = 0
--   - encoding: a finite set of n voters → a finite nonempty voter type ([Nonempty V], n ≥ 1); reason: with n = 0 the scores (|ΨΥ| + w·W_ΨΥ)/n and f are undefined (0/0); the condition excludes only that undefined case
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Corollary 4.2, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- **Corollary 4.2** (arXiv:2511.00986v2, p. 10): for any number `m` of candidates, the
deliberation-via-matching protocol with `λ = 0.5` and `w = 1` has distortion at most `4`: every
winner `A ∈ WUS_{1/2}` of `f(·; 1)` has `SC(A) ≤ 4 · SC(B)` for every candidate `B`, for every
consistent pseudometric, deliberation-tie resolution and choice of maximum matchings. -/
theorem corollary_4_2 {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (hD : IsPseudometric D) (hcons : Consistent E D)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A : C) (hA : A ∈ protocolWinners E out Mt (1 / 2) 1) (B : C) :
    socialCost D A ≤ 4 * socialCost D B := by sorry

end DeliberationMatching
