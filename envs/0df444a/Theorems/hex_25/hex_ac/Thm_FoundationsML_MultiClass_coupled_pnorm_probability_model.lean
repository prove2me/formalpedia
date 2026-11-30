-- Prove2me | Theorems.hex_25.hex_ac.Thm_FoundationsML_MultiClass_coupled_pnorm_probability_model
-- name    : FoundationsML.MultiClass.coupled_pnorm_probability_model
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:23:28.203686+00:00
-- url     : https://prove2.me/theorems/25ac6cf0-20a8-50f3-8908-0f736aefb23a
-- title:
--   Coupled $p$-norm model: $q_c=(\sum_k|f^*_k|^{p'})^{(p-p')/p'}\,\mathrm{sign}(f^*_c)|f^*_c|^{p'-1}$ (Zhang §4.4.3)
-- statement:
--   This verifies the probability model of the second coupled formulation in Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.4.3).
--
--   **Setting.** In the unconstrained background discriminative method, Eq. (16), take
--   $$
--   \psi(u)=-u,\qquad t(u)=|u|^{p'},\qquad s(u)=\tfrac1p|u|^{p/p'},\qquad p,p'>1 .
--   $$
--   For class weights $q\in\mathbb R^K$ with $\sum_cq_c=1$, the conditional risk is
--   $$
--   W(q,f)=-\sum_cq_cf_c+\frac1p\Big(\sum_k|f_k|^{p'}\Big)^{p/p'} .
--   $$
--
--   **Statement.** Let $f$ minimize $W(q,\cdot)$ over $\mathbb R^K$, and let $S=\sum_k|f_k|^{p'}$. Then:
--
--   1. $S>0$, i.e. the optimal score vector is not zero;
--   2. for every class $c$,
--   $$q_c=S^{\frac{p-p'}{p'}}\,|f_c|^{p'-2}f_c=\Big(\sum_k|f_k|^{p'}\Big)^{\frac{p-p'}{p'}}\operatorname{sign}(f_c)\,|f_c|^{p'-1}.$$
--
--   This is Zhang's displayed probability model for this formulation. It gives the class probabilities as an explicit function of the optimal scores. As Zhang remarks, the formula is less convenient than the decoupled models, since the normalization cannot simply be built into the function class.
--
--   **Formalization Note.** $\operatorname{sign}(f_c)|f_c|^{p'-1}$ is written $|f_c|^{p'-2}f_c$, which agrees with it for $f_c\ne0$ and is $0$ at $f_c=0$; this is the form of the derivative of $|u|^{p'}$ in Mathlib. Real powers are `Real.rpow`. Nonnegativity of $q$ is not needed.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.4.3, model phi(u)=-u, t(u)=|u|^{p'}, s(u)=(1/p)|u|^{p/p'} (p,p'>1), and optimality equation (17)

import Mathlib

namespace FoundationsML.MultiClass

open Finset Real

theorem coupled_pnorm_probability_model {K : ℕ} (p p' : ℝ) (hp : 1 < p) (hp' : 1 < p') (q : Fin K → ℝ)
    (hq1 : ∑ c, q c = 1) (f : Fin K → ℝ)
    (hf : ∀ g : Fin K → ℝ, -∑ c, q c * f c + (1 / p) * (∑ k, |f k| ^ p') ^ (p / p') ≤
      -∑ c, q c * g c + (1 / p) * (∑ k, |g k| ^ p') ^ (p / p')) :
    0 < ∑ k, |f k| ^ p' ∧
    ∀ c, q c = (∑ k, |f k| ^ p') ^ ((p - p') / p') * (|f c| ^ (p' - 2) * f c) := by sorry

end FoundationsML.MultiClass
