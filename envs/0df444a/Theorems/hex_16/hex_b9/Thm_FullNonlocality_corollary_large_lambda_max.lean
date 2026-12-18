-- Prove2me | Theorems.hex_16.hex_b9.Thm_FullNonlocality_corollary_large_lambda_max
-- name    : FullNonlocality.corollary_large_lambda_max
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:46:01.816746+00:00
-- url     : https://prove2.me/theorems/16b92a96-e733-5a5a-b496-455b7fc9cfb3
-- title:
--   Corollary (Sec. V) — fully nonlocal states with $\lambda_{\max}>1/2$, e.g. in $d=8$ and $d=101$ (corrected: the $d=101$ sum runs to $j=100$)
-- statement:
--   (i) There are states with a relatively large coefficient $\lambda_{\max}>1/2$ that are fully nonlocal: some Schmidt coefficients $\lambda$ on $\mathbb C^d$ have $\lambda_{\max}>1/2$ and $\sum_i\sqrt{\lambda_i}|ii\rangle$ fully nonlocal.
--
--   (ii) In $d=8$ the state $\sqrt{0.51}\,|00\rangle+\sum_{j=1}^{7}\sqrt{0.07}\,|jj\rangle$ is fully nonlocal.
--
--   (iii) In $d=101$ the state $\sqrt{0.67}\,|00\rangle+\sum_{j=1}^{100}\sqrt{0.0033}\,|jj\rangle$ is fully nonlocal.
--
--   Differences from the source:
--   - correction: d = 101 example "√0.67|00⟩ + ∑_{j=1}^{101} √0.0033|jj⟩" (p. 6), which has 102 terms and squared norm 0.67 + 101·0.0033 = 1.0033 → (iii) the d = 101 state √0.67|00⟩ + ∑_{j=1}^{100} √0.0033|jj⟩ (coefficients λ_0 = 0.67, λ_1..λ_100 = 0.0033 on Fin 101); reason: in d = 101 the Schmidt index runs to d − 1 = 100; with that upper limit the printed coefficients are exactly normalized (0.67 + 100·0.0033 = 1) and Eq. (26) with n = 102 holds (left side ≈ 0.49334 ≤ 100/202 ≈ 0.49505); the printed upper limit 101 is a typo. The planning brief's alternative (keep 101 tail terms and set λ_0 = 0.6667) needs 102 coefficients, i.e. dimension 102, where 102 MUBs are not known (102 = 2·3·17), so it is not the paper's d = 101 example
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Corollary (Sec. V), p. 6

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Corollary (Sec. V) (arXiv:2604.26605v1, p. 6): there are fully nonlocal states with
`λ_max > 1/2`; in particular (d = 8) `√0.51 |00⟩ + ∑_{j=1}^{7} √0.07 |jj⟩` and (d = 101, upper
summation index corrected from 101 to 100 = d − 1) `√0.67 |00⟩ + ∑_{j=1}^{100} √0.0033 |jj⟩` are
fully nonlocal. -/
theorem corollary_large_lambda_max :
    (∃ (d : ℕ) (lam : Fin d → ℝ), IsSchmidtCoeffs lam ∧ 1 / 2 < lamMax lam ∧
      IsFullyNonlocalState (pureState (schmidtVec lam))) ∧
    IsFullyNonlocalState (pureState (schmidtVec
      (fun j : Fin 8 => if j.val = 0 then (51 / 100 : ℝ) else 7 / 100))) ∧
    IsFullyNonlocalState (pureState (schmidtVec
      (fun j : Fin 101 => if j.val = 0 then (67 / 100 : ℝ) else 33 / 10000))) := by sorry

end FullNonlocality
