-- Prove2me | Theorems.hex_0f.hex_d6.Thm_GPhNGIDiffusion_OccupationCLT_pathwise_existence
-- name    : GPhNGIDiffusion.OccupationCLT.pathwise_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:39:41.427208+00:00
-- url     : https://prove2.me/theorems/0fd63c87-d2d7-5776-b0a2-82f18c7796f3
-- title:
--   Global pathwise existence for $dX_t=b(X_t)\,dt+\sigma\,dw_t$ with Lipschitz $b$ and continuous driving path
-- statement:
--   Let $b:\mathbb R^d\to\mathbb R^d$ be globally Lipschitz, $|b(u)-b(v)|\le L|u-v|$, let $\sigma$ be a $d\times d$ matrix, and let $w:[0,\infty)\to\mathbb R^d$ be any continuous path. Then for every $y\in\mathbb R^d$ there is a continuous $z:[0,\infty)\to\mathbb R^d$ with
--
--   $$
--   z_t=y+\int_0^t b(z_s)\,ds+\sigma w_t\qquad\text{for all }t\ge0 .
--   $$
--
--   For the limiting diffusion (1.1), $dX_t=g(X_t)\,dt+\sigma\,dB_t$ with the globally Lipschitz drift $g$, this is the pathwise form of the statement that the SDE has a (nonexplosive) solution for every starting point. It is used to define the solution map for arbitrary driving paths, for example after a Brownian path is perturbed in a Cameron–Martin direction.
--
--   **Formalization Note** The solution is obtained by Picard iteration. The forcing enters additively, so no stochastic integral is needed, and $w$ need not vanish at $0$.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, Section 1.1, paragraph after (1.1)-(1.2): 'for every x, SDE (1.1) has a unique solution (X^x_t) and the solution is nonexplosive'; classical Picard–Lindelöf theorem

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem pathwise_existence {d : ℕ} (b : E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖) (σ : Matrix (Fin d) (Fin d) ℝ)
    (w : ℝ≥0 → E d) (hw : Continuous w) (y : E d) :
    ∃ z : ℝ≥0 → E d, Continuous z ∧
      ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (w t) := by sorry

end GPhNGIDiffusion.OccupationCLT
