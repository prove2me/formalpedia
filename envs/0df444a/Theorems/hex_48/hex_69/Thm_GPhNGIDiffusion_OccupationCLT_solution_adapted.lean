-- Prove2me | Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
-- name    : GPhNGIDiffusion.OccupationCLT.solution_adapted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:42:11.261149+00:00
-- url     : https://prove2.me/theorems/4869148f-2405-5f93-a1f8-55510a3291c2
-- title:
--   The pathwise solution $X^x_t$ is $\sigma(B_r:r\le t)$-measurable
-- statement:
--   Let $b:\mathbb R^d\to\mathbb R^d$ be globally Lipschitz, $\sigma$ a $d\times d$ matrix, and $B=(B_t)_{t\ge0}$ an $\mathbb R^d$-valued process on $(\Omega,\mathcal F)$. Suppose that for every starting point $x$ and every $\omega$ the path $t\mapsto X^x_t(\omega)$ is continuous and
--   $$
--   X^x_t(\omega)=x+\int_0^t b\big(X^x_s(\omega)\big)\,ds+\sigma B_t(\omega),\qquad t\ge0 .
--   $$
--   Then for every $x$ and $t\ge0$:
--
--   1. $X^x_t$ is measurable with respect to the natural past $\mathcal F^B_t=\sigma(B_r:0\le r\le t)$;
--   2. if each $B_r$ is $\mathcal F$-measurable, then $X^x_t$ is $\mathcal F$-measurable;
--   3. under the same assumption, $(t,\omega)\mapsto X^x_t(\omega)$ is jointly measurable on $[0,\infty)\times\Omega$.
--
--   The paper works with the filtration $\mathcal F_t=\sigma(B_s:0\le s\le t)$ (p. 14) and uses throughout that the limiting diffusion $X^x$ and the mollified diffusions $X^{\varepsilon,x}$ are adapted to it — for instance when treating stochastic integrals of functions of $X^x$ and when applying Itô's formula. This statement supplies that adaptedness for every pathwise solution with Lipschitz drift.
--
--   **Formalization Note** The solution concept is the pathwise one of the mission (`IsSolution`), required for every $\omega$; no probability measure is involved in items 1–3.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, p. 14 (filtration F_t = sigma(B_s : 0<=s<=t), adaptedness of X^x and X^{eps,x} used in Section 3).

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- Adaptedness of the pathwise solution (used with `F_t = σ(B_s : s ≤ t)`, p. 14): if `b` is
Lipschitz and `X` solves `X^x_t = x + ∫₀ᵗ b(X^x_s) ds + σB_t` for every path of `B`, then for every
`x` and `t ≥ 0` the random vector `X^x_t` is measurable with respect to `σ(B_r : r ≤ t)`; if the
`B_r` are measurable, `X^x_t` is measurable and `(t, ω) ↦ X^x_t(ω)` is jointly measurable. -/
theorem solution_adapted {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (b : E d → E d) (K : ℝ≥0)
    (hb : LipschitzWith K b) (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d)
    (hB : ∀ t, Measurable (B t)) (X : E d → ℝ≥0 → Ω → E d) (hX : IsSolution b σ B X)
    (x : E d) :
    (∀ t : ℝ≥0, Measurable[⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance] (X x t)) ∧
    (∀ t : ℝ≥0, Measurable (X x t)) ∧
    Measurable (fun p : ℝ≥0 × Ω => X x p.1 p.2) := by sorry

end GPhNGIDiffusion.OccupationCLT
