-- Prove2me | Theorems.hex_02.hex_c1.Thm_EthierKurtz_twoType_timeChanged_diffusion_law
-- name    : EthierKurtz.twoType_timeChanged_diffusion_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:49:31.828253+00:00
-- url     : https://prove2.me/theorems/02c1d4b0-ef7b-4ada-852c-d717176c7cc2
-- title:
--   The time-changed limiting noise is the two-type branching diffusion
-- statement:
--   In the critical two-type setting of Ethier–Kurtz, Ch. 9, Thm 2.1, let $B_{r,c}$ ($r\in\{0,1\}$, $c\in\{0,1,2\}$) be independent standard Brownian motions with continuous paths, and $M_r$ matrices with $M_rM_r^{\mathsf T}+\bar m_r\bar m_r^{\mathsf T}=\int(k-e_r)(k-e_r)^{\mathsf T}\rho_r(dk)$, where $\bar m_r=m_r-e_r$. With $c_0=\lambda_0\mu_1/d$, $c_1=-\lambda_1\mu_0/d$, define the planar noise
--
--   $$
--   \Gamma(u)=\sum_{r}\Big(M_r\binom{B_{r,1}(c_ru)}{B_{r,2}(c_ru)}-\bar m_r\,B_{r,0}(c_ru)\Big),
--   $$
--
--   $\beta=\nu\cdot\Gamma$, $\gamma=\mu\cdot\Gamma$, $x_0=\nu\cdot z$, $w_0=\mu\cdot z$, the absorbed clock $\sigma^\prime=x_0+\beta(\sigma)$, and
--
--   $$
--   V(t)=\big(x_0+\beta(\sigma(t)),\ w_0+\gamma(\sigma(t))\big).
--   $$
--
--   Then $V$ is a continuous process solving the natural-past martingale problem for
--
--   $$
--   Af(x,w)=\frac{x}{2}\big(a_{11}f_{xx}+2a_{12}f_{xw}+a_{22}f_{ww}\big),\qquad a_{ij}=\frac{\lambda_0\mu_1\alpha_{0,i,j}-\lambda_1\mu_0\alpha_{1,i,j}}{d},
--   $$
--
--   on smooth compactly supported test functions, with initial law $\delta_{(x_0,w_0)}$, and $V_1\ge0$ almost surely.
--
--   The statement identifies the limit in Theorem 2.1 as a Brownian motion with covariance $a$ run on the clock $\int_0^tX(s)ds$, absorbed when the slow coordinate hits $0$.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), https://doi.org/10.1002/9780470316658, Ch. 9 §2 Thm 2.1 (pp. 392–393), the limit generator; time change of Brownian motion as in Ch. 6 §1.

import Definitions.hex_6e.hex_4c.Def_EthierKurtz_feedbackClock
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

namespace EthierKurtz
/-- The absorbed time-changed planar Brownian motion `V(t) = (x₀ + β(σ t), w₀ + γ(σ t))`, built
from six independent standard Brownian motions, where `(β, γ)` is the slow/fast projection of
the limiting replacement noise and `σ` solves `σ' = x₀ + β(σ)`, has the law of the continuous
diffusion with generator `x/2 (a₁₁ f_xx + 2 a₁₂ f_xw + a₂₂ f_ww)` started at `(x₀, w₀)`, and its
slow coordinate is nonnegative. -/
theorem twoType_timeChanged_diffusion_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^2) (ρ i))
    (m : Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ i, m i 0 = ∫ k, (k.1 : ℝ) ∂ρ i)
    (hm' : ∀ i, m i 1 = ∫ k, (k.2 : ℝ) ∂ρ i)
    (hmpos : ∀ i j, 0 < m i j)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η)
    (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0)
    (hν : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * ν j = 0)
    (hμ : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * μ j = -η * μ i)
    (z : Fin 2 → ℝ≥0)
    (B : Fin 2 → Fin 3 → ℝ≥0 → Ω → ℝ) (hB : ∀ r c, IsBrownianReal (B r c) P)
    (hBm : ∀ r c t, Measurable (B r c t))
    (hBc : ∀ r c w, Continuous (fun t => B r c t w))
    (hind : iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P)
    (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ r a b, ∑ c, M r a c * M r b c =
      ∫ k : ℕ × ℕ, ((if a = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if a = r then 1 else 0)) *
        ((if b = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if b = r then 1 else 0)) ∂ρ r -
      (m r a - if a = r then 1 else 0) * (m r b - if b = r then 1 else 0)) :
    let v := fun i : Fin 2 => if i = 0 then ν else μ
    let α := fun (r i j : Fin 2) => ∫ k : ℕ × ℕ,
      (v i 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v i 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) *
      (v j 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v j 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) ∂ρ r
    let d := ν 0 * μ 1 - μ 0 * ν 1
    let a := fun i j => (rate 0 * μ 1 * α 0 i j - rate 1 * μ 0 * α 1 i j) / d
    let initial : EuclideanSpace ℝ (Fin 2) :=
      (ν 0 * z 0 + ν 1 * z 1) • EuclideanSpace.single 0 1 +
      (μ 0 * z 0 + μ 1 * z 1) • EuclideanSpace.single 1 1
    let cc := fun r : Fin 2 => if r = 0 then rate 0 * μ 1 / d else -(rate 1 * μ 0 / d)
    let Γ := fun (a : Fin 2) (u : ℝ≥0) (w : Ω) => ∑ r : Fin 2,
      ((∑ c : Fin 2, M r a c * B r c.succ (Real.toNNReal (cc r * u)) w) -
        (m r a - if a = r then 1 else 0) * B r 0 (Real.toNNReal (cc r * u)) w)
    let β := fun (u : ℝ≥0) (w : Ω) => ∑ a : Fin 2, ν a * Γ a u w
    let γ := fun (u : ℝ≥0) (w : Ω) => ∑ a : Fin 2, μ a * Γ a u w
    let x₀ : ℝ := ν 0 * z 0 + ν 1 * z 1
    let w₀ : ℝ := μ 0 * z 0 + μ 1 * z 1
    let V := fun (t : ℝ≥0) (w : Ω) =>
      (x₀ + β (feedbackClock x₀ (fun u => β u w) t) w) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (w₀ + γ (feedbackClock x₀ (fun u => β u w) t) w) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    IsContinuousDiffusionLaw (fun x i j => x 0 * a i j) (fun _ => 0)
        (Measure.dirac initial) P V ∧
      ∀ᵐ w ∂P, ∀ t, 0 ≤ V t w 0 := by sorry
