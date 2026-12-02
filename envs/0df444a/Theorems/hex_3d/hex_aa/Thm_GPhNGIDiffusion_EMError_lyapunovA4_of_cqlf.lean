-- Prove2me | Theorems.hex_3d.hex_aa.Thm_GPhNGIDiffusion_EMError_lyapunovA4_of_cqlf
-- name    : GPhNGIDiffusion.EMError.lyapunovA4_of_cqlf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:29:09.812889+00:00
-- url     : https://prove2.me/theorems/3daa2d0a-c85b-563a-b560-ed4031d4445d
-- title:
--   The function (A.4) built from a CQLF $\tilde Q$ is a $C^2$ Lyapunov function: $\mathcal AV\le -c_1V+\breve c_1$
-- statement:
--   Let $R=(I-P')\operatorname{diag}(v)$, $e=(1,\dots,1)'$, and let $\tilde Q$ be a common quadratic Lyapunov function for the pair $(-R,-(I-pe')R)$: $\tilde Q$ is positive definite, $\tilde QR+R'\tilde Q$ is positive definite and $\tilde Q(I-pe')R+R'(I-ep')\tilde Q$ is positive semidefinite. Let $\phi$ be the $C^2$ cutoff
--   $$
--   \phi(z)=\begin{cases} z, & z\ge 0,\\ -\tfrac12, & z\le -1,\\ -\tfrac12 z^4-z^3+z, & -1<z<0.\end{cases}
--   $$
--   Then there are constants $\kappa>0$, $\hat c_2>0$ and $c_1,\breve c_1>0$ such that
--   $$
--   V(y)=(e'y)^2+\kappa\,[y-p\phi(e'y)]'\tilde Q\,[y-p\phi(e'y)]+\hat c_2,\qquad y\in\mathbb R^d,
--   $$
--   satisfies:
--
--   1. $V\in C^2(\mathbb R^d,\mathbb R_+)$;
--   2. $\hat c_1|y|^2\le V(y)\le\hat C|y|^2+\hat C'$ for all $y$, with positive constants (A.5);
--   3. $|\nabla V(y)|\le C(1+|y|)$ for all $y$ (A.6);
--   4. $\mathcal AV(y)\le -c_1V(y)+\breve c_1$ for all $y$ (A.7), where $\mathcal Af=\langle\nabla f,g\rangle+\tfrac12\langle\sigma\sigma',\nabla^2 f\rangle_{HS}$ is the generator of the limiting diffusion with drift $g(x)=-\beta p-Rx+(R-\alpha I)p(e'x)^+$.
--
--   This is the Foster–Lyapunov drift condition for the limiting diffusion; together with Dieker–Gao's Theorem 1 (existence of $\tilde Q$) it gives the milestone (A.4)–(A.7).
--
--   **Formalization Note** The conclusion is the predicate `IsLyapunovFn` applied to `lyapunovA4 M Q κ c2`, the function of (A.4).
-- source:
--   Dieker & Gao, arXiv:1107.2873v3, Section 5.3: (5.24), Proposition 4 and proof of Theorem 3 (pp. 16-20); Jin-Pang-Xu-Xu arXiv:2209.07361v1, Appendix A, (A.1)-(A.7), pp. 23-24

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov

open Matrix

namespace GPhNGIDiffusion.EMError

/-- Dieker–Gao, Proposition 4 and proof of Theorem 3, with (A.5)–(A.7) of the source: for every
common quadratic Lyapunov function `Q` of the pair `(−R, −(I − pe′)R)` there are constants
`κ, ĉ₂ > 0` and `c₁, c̆₁` such that `V(y) = (e′y)² + κ[y − pφ(e′y)]′Q[y − pφ(e′y)] + ĉ₂` is a `C²`
Lyapunov function of the model: (A.5), (A.6) and `AV ≤ −c₁V + c̆₁` (A.7). -/
theorem lyapunovA4_of_cqlf {d : ℕ} (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosDef)
    (h1 : (Q * M.R + M.Rᵀ * Q).PosDef)
    (h2 : (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef) :
    ∃ κ c2 c₁ c₁' : ℝ, 0 < κ ∧ 0 < c2 ∧ IsLyapunovFn M (lyapunovA4 M Q κ c2) c₁ c₁' := by sorry

end GPhNGIDiffusion.EMError
