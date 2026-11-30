-- Prove2me | Theorems.hex_3f.hex_2b.Thm_FatkhullinPolyak_Flow_slqr_quadratic_growth
-- name    : FatkhullinPolyak.Flow.slqr_quadratic_growth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:39:01.6426+00:00
-- url     : https://prove2.me/theorems/3f2b26e0-27b7-54d7-b4f4-4f3fb57af359
-- title:
--   Quadratic growth $\mu\|K-K_*\|_F^2\le 2(f_S(K)-f_S(K_*))$ on $\mathcal S_0$
-- statement:
--   Consider state feedback ($C=I$) with $B\neq0$ and $Q,R,\Sigma\succ0$. Let $K_0\in\mathcal S$, let $K_*\in\mathcal S$ be a minimum point of $f_S$ on $\mathcal S$, and let $\mu$ be the constant (3.11),
--
--   $$\mu=\frac{\lambda_1(R)\lambda_1^2(\Sigma)\lambda_1(Q)}{8f_S(K_*)\big(\|A\|+\|B\|^2f_S(K_0)/(\lambda_1(\Sigma)\lambda_1(R))\big)^2}.$$
--
--   Then for every $K\in\mathcal S_0=\{K\in\mathcal S:f_S(K)\le f_S(K_0)\}$
--
--   $$\mu\,\|K-K_*\|_F^2\le 2\big(f_S(K)-f_S(K_*)\big).$$
--
--   The estimate comes from the identity $f_S(K)-f_S(K_*)=\mathrm{Tr}\big((K-K_*)^\top R(K-K_*)Y(K)\big)$, obtained by subtracting the Lyapunov equations (C.3), (C.4) as in the proof of Lemma C.1 and using the optimality condition $RK_*=B^\top X(K_*)$, combined with the eigenvalue bounds of Lemmas C.1–C.3. It converts the decay of $f_S(K_t)-f_S(K_*)$ along the gradient flow into the convergence (4.3) of $K_t$ to $K_*$.
--
--   **Formalization Note** $\mu$ is the platform constant `muLPL`.
-- source:
--   Fatkhullin, Polyak, Optimizing Static Linear Feedback: Gradient Method, arXiv:2004.09875v2, p. 17-18, proof of Lemma C.1 (eqs. (C.3)-(C.6)), Lemmas C.2-C.3, and p. 10, Theorem 3.17 (constant (3.11)), Theorem 4.1 eq. (4.3)

import Mathlib
import Definitions.hex_f0.hex_7d.Def_FatkhullinPolyak_Flow_LQR
import Definitions.hex_8a.hex_5c.Def_FatkhullinPolyak_Flow_LPLConstant

namespace FatkhullinPolyak.Flow

open Matrix

theorem slqr_quadratic_growth {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C = 1)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (hK₀ : K₀ ∈ stabSet A B C)
    (Kstar : Matrix (Fin m) (Fin n) ℝ) (hKstar : Kstar ∈ stabSet A B C)
    (hopt : ∀ K ∈ stabSet A B C, cost A B C Q R Sig Kstar ≤ cost A B C Q R Sig K) :
    ∀ K ∈ sublevel A B C Q R Sig K₀,
      muLPL A B Q R Sig K₀ Kstar * frobNorm (K - Kstar) ^ 2 ≤
        2 * (cost A B C Q R Sig K - cost A B C Q R Sig Kstar) := by sorry

end FatkhullinPolyak.Flow
