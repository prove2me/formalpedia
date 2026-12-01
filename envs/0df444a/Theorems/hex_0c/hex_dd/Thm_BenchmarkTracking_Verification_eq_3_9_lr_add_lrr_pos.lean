-- Prove2me | Theorems.hex_0c.hex_dd.Thm_BenchmarkTracking_Verification_eq_3_9_lr_add_lrr_pos
-- name    : BenchmarkTracking.Verification.eq_3_9_lr_add_lrr_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:44:25.712696+00:00
-- url     : https://prove2.me/theorems/0cddd11c-7de6-5dfc-a686-9182f7b54302
-- title:
--   For the explicit $l$ of (3.9): $l_r+l_{rr}>0$
-- statement:
--   Let the model parameters satisfy the standing assumptions, and let $\rho>\frac{\alpha^2p}{2(1-p)}$, $\rho>\mu_Z$ and $\mu_Z>\kappa_2$. Let
--   $$
--   l(r,z)=C_1\beta^{-\frac p{1-p}}e^{\frac p{1-p}r}+C_2\beta e^{-r}+z\Big(\beta e^{-r}-\frac\beta\ell e^{-\ell r}\Big)
--   $$
--   be the explicit function (3.9), with $C_1,C_2$ of (3.10) and $\ell$ of (3.12). Then for all $(r,z)\in\mathbb R^2_+$
--   $$
--   l_r(r,z)+l_{rr}(r,z)>0 .
--   $$
--
--   This is the part of Lemma 3.2 used in the proof of Theorem 3.1: since $\hat u_{yy}=y^{-2}(v_r+v_{rr})$ and $v=l+\psi$, it gives, together with Remark 3.6 ($\psi_r+\psi_{rr}>0$), the strict convexity of $y\mapsto\hat u(y,h,z)$.
--
--   **Formalization Note** The derivatives are one-sided derivatives within $[0,\infty)$ (`pd2₁`).
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 18, Proof of Theorem 3.1 ('u_yy = (v_rr + v_r)/y^2 > 0 by applying Lemma 3.2'); explicit form (3.9)-(3.12), pp. 9-10

import Mathlib
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open Set

namespace BenchmarkTracking.Verification

theorem eq_3_9_lr_add_lrr_pos {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ)
    (hρp : M.alpha ^ 2 * M.p / (2 * (1 - M.p)) < ρ) (hρZ : M.muZ < ρ) (hZ : M.kappa2 < M.muZ) :
    ∀ r z : ℝ, 0 ≤ r → 0 ≤ z →
      0 < pd2₁ (fun r z =>
          M.C1 ρ * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) +
            M.C2 ρ * M.beta * Real.exp (-r) +
            z * (M.beta * Real.exp (-r) - M.beta / M.ell ρ * Real.exp (-(M.ell ρ * r)))) (Ici 0) r z +
        pd2₁ (pd2₁ (fun r z =>
          M.C1 ρ * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) +
            M.C2 ρ * M.beta * Real.exp (-r) +
            z * (M.beta * Real.exp (-r) - M.beta / M.ell ρ * Real.exp (-(M.ell ρ * r)))) (Ici 0))
          (Ici 0) r z := by sorry

end BenchmarkTracking.Verification
