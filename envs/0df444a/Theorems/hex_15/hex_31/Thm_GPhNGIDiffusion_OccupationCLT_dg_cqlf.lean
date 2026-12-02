-- Prove2me | Theorems.hex_15.hex_31.Thm_GPhNGIDiffusion_OccupationCLT_dg_cqlf
-- name    : GPhNGIDiffusion.OccupationCLT.dg_cqlf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:33:51.369412+00:00
-- url     : https://prove2.me/theorems/15318098-c363-5eff-b985-ee19da65f3a1
-- title:
--   Dieker–Gao CQLF for $(-R,\,-(I-pe')R)$
-- statement:
--   Existence of a common quadratic Lyapunov function (CQLF) for the pair $(-R,\,-(I-pe')R)$.
--
--   Let $p\in\mathbb R^d$ be a probability vector, $e=(1,\dots,1)'$, and $R=(I-P')\,\mathrm{diag}(v)$ as in the model of (1.1). Here $v_k>0$, and $P$ is substochastic with $I-P$ invertible, so $R$ is a nonsingular M-matrix with $e'R\ge 0'$. Then there is a symmetric matrix $\tilde Q$ such that
--
--   1. $\tilde Q$ is positive definite;
--   2. $\tilde Q R+R'\tilde Q$ is positive definite;
--   3. $\tilde Q(I-pe')R+R'(I-ep')\tilde Q$ is positive semidefinite.
--
--   Equivalently, $L(y)=y'\tilde Qy$ is a CQLF for the pair $(B_1,B_2)=(-R,-(I-pe')R)$ in the sense of Dieker–Gao, Definition 5: $\tilde QB_1+B_1'\tilde Q<0$ and $\tilde QB_2+B_2'\tilde Q\le 0$.
--
--   This is the second half of Dieker–Gao, Theorem 1. The matrix $\tilde Q$ is the key ingredient of the Lyapunov function $V(y)=(e'y)^2+\kappa\,[y-p\phi(e'y)]'\tilde Q\,[y-p\phi(e'y)]$ used for positive recurrence and moment bounds (Dieker–Gao, Proposition 4; Jin–Pang–Xu–Xu, Appendix A).
--
--   **Formalization Note** `Matrix.PosDef` and `Matrix.PosSemidef` include symmetry of the matrix. The hypotheses are the standing assumptions bundled in `Model`; the mean condition $e'R^{-1}p=1$ and ellipticity are not needed but are part of the structure.
-- source:
--   Dieker & Gao (2013), Positive recurrence of piecewise Ornstein–Uhlenbeck processes and common quadratic Lyapunov functions, Ann. Appl. Probab. 23(4), 1291–1317, https://doi.org/10.1214/12-AAP870 , Theorem 1 (second pair) with Definition 5 (CQLF) and Assumption 1 (e'R ≥ 0); used in Jin, Pang, Xu, Xu (2022), arXiv:2209.07361v1, Appendix A

import Mathlib
import Definitions.hex_9a.hex_ff.Def_GPhNGIDiffusion_OccupationCLT_Model
open Matrix

namespace GPhNGIDiffusion.OccupationCLT

theorem dg_cqlf {d : ℕ} (M : Model d) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosDef ∧ (Q * M.R + M.Rᵀ * Q).PosDef ∧
      (Q * ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R) +
        ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R)ᵀ * Q).PosSemidef := by sorry

end GPhNGIDiffusion.OccupationCLT
