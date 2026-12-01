-- Prove2me | Theorems.hex_2e.hex_15.Thm_BenchmarkTracking_Verification_eq_3_9_solves_3_8
-- name    : BenchmarkTracking.Verification.eq_3_9_solves_3_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:20:00.586005+00:00
-- url     : https://prove2.me/theorems/2e15098a-6f6c-5d95-b952-c3939eb93d69
-- title:
--   The explicit form (3.9) solves the Neumann problem (3.8)
-- statement:
--   Let the model parameters satisfy the standing assumptions, and let
--   $$
--   \rho>\frac{\alpha^2p}{2(1-p)},\qquad \rho>\mu_Z,\qquad \mu_Z>\kappa_2 .
--   $$
--   Let $C_1,C_2$ be the constants (3.10) and $\ell$ the positive root (3.12) of (3.11). Then the explicit function (3.9),
--   $$
--   l(r,z)=C_1\beta^{-\frac p{1-p}}e^{\frac p{1-p}r}+C_2\beta e^{-r}+z\Big(\beta e^{-r}-\frac\beta\ell e^{-\ell r}\Big),\qquad (r,z)\in\mathbb R_+^2,
--   $$
--   is a classical solution of the Neumann problem (3.8): it is $C^2$ on $\mathbb R^2_+$,
--   $$
--   \frac{\alpha^2}2l_{rr}+\Big(\frac{\alpha^2}2-\rho\Big)l_r+\frac12\sigma_Z^2z^2l_{zz}+\mu_Zzl_z+\kappa_2zl_{rz}+(\kappa_2-\mu_Z)\beta ze^{-r}+\frac{1-p}p\beta^{-\frac p{1-p}}e^{\frac p{1-p}r}=\rho l
--   $$
--   on $(0,\infty)^2$, and $l_r(0,z)=0$ for all $z\ge0$.
--
--   This is the deterministic half of Lemma 3.2: the closed form (3.9) solves (3.8). Combined with the identification of the two expectations in (3.7) with the functions $f$ and $z\psi$ of Appendix A, it yields Lemma 3.2.
--
--   **Formalization Note** Partial derivatives are one-sided derivatives within $[0,\infty)$ in each coordinate (`pd2₁`, `pd2₂`), as in `IsClassicalSol38`.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, pp. 9-10, Lemma 3.2, eqs. (3.8)-(3.12); Appendix A, Sketch of Proof of Lemma 3.2, pp. 31-32

import Mathlib
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open Set

namespace BenchmarkTracking.Verification

theorem eq_3_9_solves_3_8 {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ)
    (hρp : M.alpha ^ 2 * M.p / (2 * (1 - M.p)) < ρ) (hρZ : M.muZ < ρ) (hZ : M.kappa2 < M.muZ) :
    IsClassicalSol38 M ρ (fun r z =>
      M.C1 ρ * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) +
        M.C2 ρ * M.beta * Real.exp (-r) +
        z * (M.beta * Real.exp (-r) - M.beta / M.ell ρ * Real.exp (-(M.ell ρ * r)))) := by sorry

end BenchmarkTracking.Verification
