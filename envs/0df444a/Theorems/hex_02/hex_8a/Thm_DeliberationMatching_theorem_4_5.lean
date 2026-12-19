-- Prove2me | Theorems.hex_02.hex_8a.Thm_DeliberationMatching_theorem_4_5
-- name    : DeliberationMatching.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:51.860403+00:00
-- url     : https://prove2.me/theorems/028a5ddc-ed88-585e-b819-1531326d653a
-- title:
--   Theorem 4.5 — with $\lambda=1/2$, $w=1$, distortion at least 4 (every $m\ge3$)
-- statement:
--   Let $\lambda=1/2$ and $w=1$. For every $m\ge3$ there are a finite electorate, rankings of $m$ candidates, a consistent pseudometric, a deliberation-tie resolution and a choice of maximum matchings, and candidates $A,B$ with $A\in\mathrm{WUS}_{1/2}$ of $f(\cdot;1)$, $SC(B)>0$ and $SC(A)\ge4\,SC(B)$.
--
--   Differences from the source:
--   - reading: has distortion at least 4 → for every m ≥ 3 an instance with m candidates in which a WUS_{1/2} winner A has SC(A) ≥ 4·SC(B), SC(B) > 0; reason: the sentence before the theorem: 'distortion exactly 4 for any m ⩾ 3 candidates'; the winner is any member of WUS_{1/2}, not Copeland's argmax
--   - encoding: a latent metric space containing voters and candidates as points → a pseudometric on V ⊕ C (distinct voters or candidates may be at distance 0); reason: the paper's instances co-locate voters and candidates; a metric space of points is exactly a pseudometric on the labels
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Theorem 4.5, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- **Theorem 4.5** (arXiv:2511.00986v2, p. 10): the deliberation-via-matching protocol with
`λ = 0.5`, `w = 1` has distortion at least `4`, for every number `m ≥ 3` of candidates: there are
a finite electorate, rankings of `m` candidates, a consistent pseudometric, a deliberation-tie
resolution and a choice of maximum matchings under which some winner `A ∈ WUS_{1/2}` of `f(·; 1)`
has `SC(A) ≥ 4 · SC(B)` for a candidate `B` with `SC(B) > 0`. -/
theorem theorem_4_5 (m : ℕ) (hm : 3 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (E : Election V (Fin m)) (D : V ⊕ Fin m → V ⊕ Fin m → ℝ) (out : V → V → Fin m → Fin m → Prop)
      (Mt : Fin m → Fin m → Finset (V × V)),
      IsPseudometric D ∧ Consistent E D ∧ IsDeliberationOutcome D out ∧ IsMatchingSystem E Mt ∧
      ∃ A B : Fin m, A ∈ protocolWinners E out Mt (1 / 2) 1 ∧ 0 < socialCost D B ∧
        4 * socialCost D B ≤ socialCost D A := by sorry

end DeliberationMatching
