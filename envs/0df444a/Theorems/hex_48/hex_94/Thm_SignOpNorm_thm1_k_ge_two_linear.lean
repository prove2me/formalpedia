-- Prove2me | Theorems.hex_48.hex_94.Thm_SignOpNorm_thm1_k_ge_two_linear
-- name    : SignOpNorm.thm1_k_ge_two_linear
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:37:34.807857+00:00
-- url     : https://prove2.me/theorems/489408bc-68d5-5825-897a-ca18fcde2177
-- title:
--   Theorem 1, case $k\ge2$: $f(x)=\lambda x$ attains $|J(f)|=\tfrac12N_k(f)$
-- statement:
--   Let $f_1(x)=x$. Then $f_1\in C^k(I)$ for every $k$, and
--   $$J(f_1)=\int_{-1}^1|x|\,dx=1,\qquad a_0(f_1)=a_1(f_1)=1,\qquad a_j(f_1)=0\ (j\ge2).$$
--   Consequently, for every $k\ge2$ and every $\lambda\ne0$, the function $x\mapsto\lambda x$ satisfies
--   $$|J(\lambda f_1)|=\tfrac12\,N_k(\lambda f_1).$$
--
--   This shows that the bound $\tfrac12$ for $k\ge2$ is attained.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Proof of Theorem 1, case k>=2, parts (L) and '<=' of (E)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem thm1_k_ge_two_linear :
    (∀ k : ℕ, IsCk k (fun x : ℝ => x)) ∧ J (fun x : ℝ => x) = 1 ∧
    supNormDeriv 0 (fun x : ℝ => x) = 1 ∧ supNormDeriv 1 (fun x : ℝ => x) = 1 ∧
    (∀ j : ℕ, 2 ≤ j → supNormDeriv j (fun x : ℝ => x) = 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ t : ℝ, t ≠ 0 →
      |J (fun x : ℝ => t * x)| = 1 / 2 * normCk k (fun x : ℝ => t * x)) := by sorry

end SignOpNorm
