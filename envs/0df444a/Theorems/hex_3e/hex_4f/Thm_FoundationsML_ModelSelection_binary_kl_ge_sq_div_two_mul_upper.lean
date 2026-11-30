-- Prove2me | Theorems.hex_3e.hex_4f.Thm_FoundationsML_ModelSelection_binary_kl_ge_sq_div_two_mul_upper
-- name    : FoundationsML.ModelSelection.binary_kl_ge_sq_div_two_mul_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:40:19.369989+00:00
-- url     : https://prove2.me/theorems/3e4ffa4a-b6e4-5f9a-b358-db3f4990e347
-- title:
--   Binary relative entropy above the mean: $\mathrm{kl}(q\|p)\ge(q-p)^2/(2q)$ for $0<p\le q<1$
-- statement:
--   A quadratic lower bound on the binary relative entropy, with variance-sensitive constant, for deviations above the mean.
--
--   For real numbers $p,q$ with $0<p\le q<1$, let
--   $$\mathrm{kl}(q\,\|\,p)=q\log\frac qp+(1-q)\log\frac{1-q}{1-p}$$
--   be the relative entropy between the Bernoulli distributions with parameters $q$ and $p$. Then
--   $$\mathrm{kl}(q\,\|\,p)\ \ge\ \frac{(q-p)^2}{2q}.$$
--
--   Combined with the relative-entropy Chernoff bound `holdout_error_kl_chernoff_upper`, $\mathbb P[\widehat R_S\ge q]\le e^{-m\,\mathrm{kl}(q\|R)}$, this gives the multiplicative upper tail $\mathbb P[\widehat R_S\ge(1+\gamma)R]\le e^{-mR\gamma^2/(2(1+\gamma))}$ (take $q=(1+\gamma)R<1$). Together with `binary_kl_ge_sq_div_two_mul_lower` it shows $\mathrm{kl}(q\|p)\ge(q-p)^2/(2\max(p,q))$ for all $0<p,q<1$. Unlike Pinsker's bound $2(q-p)^2$, this constant improves when both parameters are small.
-- source:
--   M. Mitzenmacher, E. Upfal, Probability and Computing, Cambridge Univ. Press 2005, Theorem 4.4 and its proof (upper-tail multiplicative Chernoff exponent); Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (Chernoff bounds) and Section 4.4

import Mathlib

namespace FoundationsML.ModelSelection

/-- Lower bound on the binary relative entropy above the mean: for `0 < p ≤ q < 1`,
`kl(q ‖ p) ≥ (q − p)² / (2q)` (Mitzenmacher & Upfal, *Probability and Computing*, 2005, upper-tail
multiplicative Chernoff exponent, Theorem 4.4; links the relative-entropy Chernoff bound to the multiplicative Chernoff bound used
for hold-out errors, Mohri, Rostamizadeh & Talwalkar 2018, Appendix D / Section 4.4). -/
theorem binary_kl_ge_sq_div_two_mul_upper (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hq1 : q < 1) :
    (q - p) ^ 2 / (2 * q) ≤
      q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by sorry

end FoundationsML.ModelSelection
