-- Prove2me | Theorems.hex_01.hex_d4.Thm_FullNonlocality_theorem_appE
-- name    : FullNonlocality.theorem_appE
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:24.72362+00:00
-- url     : https://prove2.me/theorems/01d42565-0596-5e47-9a55-91f2dd772f76
-- title:
--   Theorem (Appendix E) — $\sum\sqrt{\lambda_i}|ii\rangle$ is fully nonlocal if $\frac2n\lambda_{\max}+\frac{n-2}n(\min_jf(\lambda_j))^2\le\frac{n-2}{2n-2}$
-- statement:
--   Suppose there are at least $n\ge2$ mutually unbiased bases in dimension $d$. Let $\lambda$ be Schmidt coefficients on $\mathbb C^d$ and $f(\lambda)=\sum_j|\lambda_j-\lambda|+\lambda\sqrt d$. If
--   $$\frac2n\lambda_{\max}+\frac{n-2}n\Big(\min_{\lambda\in\{\lambda_j\}_j}f(\lambda)\Big)^2\le\frac{n-2}{2n-2}\qquad\text{(E1)}$$
--   then the state $|\psi\rangle_{AB}=\sum_{i=0}^{d-1}\sqrt{\lambda_i}|ii\rangle$ is fully nonlocal.
--
--   Differences from the source:
--   - encoding: "at least n MUBs" with n unrestricted in the statement → n ≥ 2; reason: at n = 1 the right side (n − 2)/(2n − 2) = −1/0 is undefined; Lean's x/0 = 0 would make (E1) read 2λ_max ≤ (min f)², which λ = (1/2, 1/2, 0) in d = 3 satisfies although that state is not fully nonlocal in any finite scenario (pp. 3, 5); n ≥ 2 excludes only the undefined case
--   - encoding: min_{λ∈{λ_j}_j} f(λ), λ_max → ⨅ j, f(λ_j) and ⨆ i, λ_i over Fin d; reason: finite nonempty index, so minimum and maximum
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Theorem (Appendix E), p. 13

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Definitions.hex_87.hex_2f.Def_FullNonlocality_MUBPostMeas

set_option autoImplicit false

namespace FullNonlocality

/-- Theorem (Appendix E) (arXiv:2604.26605v1, Eq. (E1), p. 13): if there are at least `n ≥ 2`
mutually unbiased bases in dimension `d`, the state `∑_{i<d} √λ_i |ii⟩` is fully nonlocal if
`(2/n) λ_max + ((n − 2)/n) (min_{λ ∈ {λ_j}} f(λ))² ≤ (n − 2)/(2n − 2)`, with
`f(λ) = ∑_j |λ_j − λ| + λ √d`. -/
theorem theorem_appE (d n : ℕ) (hn : 2 ≤ n)
    (hMUB : ∃ e : Fin n → Fin d → Fin d → ℂ, IsMUBFamily e)
    (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (hcond : 2 / (n : ℝ) * lamMax lam + ((n : ℝ) - 2) / n * (⨅ j, overlapFun lam (lam j)) ^ 2 ≤
      ((n : ℝ) - 2) / (2 * n - 2)) :
    IsFullyNonlocalState (pureState (schmidtVec lam)) := by sorry

end FullNonlocality
