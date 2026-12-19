-- Prove2me | Theorems.hex_16.hex_c9.Thm_DeliberationMatching_distortion_lower_bound_three
-- name    : DeliberationMatching.distortion_lower_bound_three
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:51.670496+00:00
-- url     : https://prove2.me/theorems/16c90aac-3113-5414-94af-5c583ad68c9e
-- title:
--   Main result of Section 5.6 — for every $(\lambda,w)$ the protocol has distortion at least 3, for every choice of matchings
-- statement:
--   For every $\lambda\in[1/2,1]$, $w\ge0$ and $\varepsilon>0$ there are a finite instance (electorate, candidates, rankings, consistent pseudometric, deliberation-tie resolution) and candidates $A,B$ with $SC(B)>0$ and $SC(A)\ge(3-\varepsilon)\,SC(B)$ such that $A$ is a winner of the deliberation-via-matching protocol with parameters $(\lambda,w)$ (i.e. $A\in\mathrm{WUS}_\lambda$ of $f(\cdot;w)$) for **every** choice of maximum matchings. Together with Theorem 1.1, the bound 3 is tight.
--
--   Differences from the source:
--   - reading: for any (λ, w), there is an instance with distortion at least 3 → for every ε > 0 a finite instance with SC(A) ≥ (3 − ε)·SC(B), SC(B) > 0; reason: distortion is a supremum; the paper's instances (Examples 5.14–5.16) have unit mass with masses such as AC_max that can be irrational, so finite electorates approach 3
--   - reading: any (λ, w) → λ ∈ [1/2, 1], w ≥ 0; reason: the protocol's parameter space (Section 3, p. 7)
--   - reading: footnote 4: the lower bound also applies when the maximum matching is chosen benignly → A is a winner for every choice of maximum matchings; reason: p. 26 (PDF 28): 'the lower bounds hold for every maximum cardinality matching'
--   - encoding: a latent metric space containing voters and candidates as points → a pseudometric on V ⊕ C (distinct voters or candidates may be at distance 0); reason: the paper's instances co-locate voters and candidates; a metric space of points is exactly a pseudometric on the labels
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 5.6, pp. 24–26 (PDF 26–28), stated in the introduction p. 3 (PDF 5); Appendix A.3

import Mathlib
import Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- **Main result of Section 5.6** (arXiv:2511.00986v2, p. 3 and pp. 24–26): for every
`λ ∈ [1/2, 1]` and `w ≥ 0` the deliberation-via-matching protocol has distortion at least `3`,
even when the maximum matchings are chosen benignly. For every `ε > 0` there is a finite
instance (electorate, candidates, consistent pseudometric, deliberation-tie resolution) and
candidates `A`, `B` with `SC(B) > 0` and `SC(A) ≥ (3 − ε) · SC(B)` such that `A` is a winner
(`A ∈ WUS_λ` of `f(·; w)`) for **every** choice of maximum matchings. -/
theorem distortion_lower_bound_three (lam w : ℝ) (hlam₁ : 1 / 2 ≤ lam) (hlam₂ : lam ≤ 1)
    (hw : 0 ≤ w) (ε : ℝ) (hε : 0 < ε) :
    ∃ (V C : Type) (_ : Fintype V) (_ : Nonempty V) (_ : Fintype C)
      (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (out : V → V → C → C → Prop),
      IsPseudometric D ∧ Consistent E D ∧ IsDeliberationOutcome D out ∧
      ∃ A B : C, 0 < socialCost D B ∧ (3 - ε) * socialCost D B ≤ socialCost D A ∧
        ∀ Mt : C → C → Finset (V × V), IsMatchingSystem E Mt →
          A ∈ protocolWinners E out Mt lam w := by sorry

end DeliberationMatching
