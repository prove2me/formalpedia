-- Prove2me | Theorems.hex_47.hex_e7.Thm_QLSSimOpt_lemma_5_4
-- name    : QLSSimOpt.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:20.605409+00:00
-- url     : https://prove2.me/theorems/47e79f1c-d63b-5e6d-8928-1b4aa6433d3e
-- title:
--   Lemma 5.4 — the correction polynomial c_{κ,η} = (1 + 2p_{1/κ,η})/4 is even, |c| ≤ 3/4 on [−1,1], η/2-close to (1 + κ⁻²x⁻²)/4
-- statement:
--   For $\kappa\ge2$, $0<\eta<1/2$ and every real polynomial $p=p_{1/\kappa,\eta}$ with the properties of Lemma 2.5 at $\delta=1/\kappa$, $\varepsilon=\eta$ (real and even, $|p(x)|\le1$ for $|x|\le1$, $|p(x)-\kappa^{-2}/(2x^2)|\le\eta$ for $1/\kappa\le|x|\le1$), the polynomial $c_{\kappa,\eta}=(1+2p)/4$ (37) is real and even with $\deg c_{\kappa,\eta}\le\deg p$ (hence of degree $O(\kappa\log(1/\eta))$ whenever $\deg p=O(\kappa\log(1/\eta))$, as Lemma 2.5 provides), $|c_{\kappa,\eta}(x)|\le3/4$ for $|x|\le1$, and $|c_{\kappa,\eta}(x)-(1+\kappa^{-2}x^{-2})/4|\le\eta/2$ for $1/\kappa\le|x|\le1$.
--
--   Differences from the source:
--   - generalization: "let p_{1/κ,η} be the polynomial from Lemma 2.5 … c_{κ,η} is a real even polynomial of degree O(κ log(1/η))" → for every polynomial p with Lemma 2.5's evenness, boundedness and approximation properties; deg c ≤ deg p; reason: Lemma 2.5 is quoted from [GSLW19, Corollary 67] and is not an item; the degree O(κ log(1/η)) of c is inherited from p exactly through deg c ≤ deg p, and Lemma 5.5 asserts the existence of such a p of degree O(κ log(1/η))
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 5.4, p. 22

import Mathlib
import Definitions.hex_3d.hex_08.Def_QLSSimOpt_Refine

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 5.4 (correction polynomial), arXiv:2609.33686v1, p. 22, for every polynomial `p` with the
properties of Lemma 2.5 at `δ = 1/κ`, `ε = η` (the paper's `p_{1/κ,η}`): for `κ ≥ 2`, `0 < η < 1/2`,
`c_{κ,η} = (1 + 2p)/4` (37) is a real even polynomial of degree at most `deg p` (so `O(κ log(1/η))`
when `deg p = O(κ log(1/η))`, Lemma 2.5), `|c_{κ,η}(x)| ≤ 3/4` for `|x| ≤ 1`, and
`|c_{κ,η}(x) − (1 + κ⁻²x⁻²)/4| ≤ η/2` for `1/κ ≤ |x| ≤ 1`. -/
theorem lemma_5_4 (κ η : ℝ) (p : Polynomial ℝ) (hκ : 2 ≤ κ) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hp : IsNegPowApprox κ⁻¹ η p) :
    (∀ x : ℝ, (corrPoly p).eval (-x) = (corrPoly p).eval x) ∧
    (corrPoly p).natDegree ≤ p.natDegree ∧
    (∀ x : ℝ, |x| ≤ 1 → |(corrPoly p).eval x| ≤ 3 / 4) ∧
    ∀ x : ℝ, κ⁻¹ ≤ |x| → |x| ≤ 1 →
      |(corrPoly p).eval x - (1 + (κ ^ 2)⁻¹ * (x ^ 2)⁻¹) / 4| ≤ η / 2 := by sorry

end QLSSimOpt
