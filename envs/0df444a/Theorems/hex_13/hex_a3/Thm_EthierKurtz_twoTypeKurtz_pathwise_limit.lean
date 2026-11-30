-- Prove2me | Theorems.hex_13.hex_a3.Thm_EthierKurtz_twoTypeKurtz_pathwise_limit
-- name    : EthierKurtz.twoTypeKurtz_pathwise_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:42:45.606341+00:00
-- url     : https://prove2.me/theorems/13a32c58-29b0-59fd-86fe-8e20b17afffa
-- title:
--   Deterministic stability of the critical two-type time-change construction
-- statement:
--   Assume the critical two-type setting: $\lambda_r>0$, positive mean matrix $m$, $B\nu=0$ with $\nu>0$, $B\mu=-\eta\mu$ with $\eta>0$ and $\mu_0\mu_1<0$, where $B_{ij}=\lambda_i(m_{ij}-\delta_{ij})$; $z\in[0,\infty)^2$. Let $c_0=\lambda_0\mu_1/d$, $c_1=-\lambda_1\mu_0/d$ with $d=\nu_0\mu_1-\mu_0\nu_1$ (both positive). For each $n$ let deterministic positive gaps $g^{(n)}_{r,i}$ and offspring $k^{(n)}_{r,i}$ be given such that the random-time-change paths $Z_n$ started at $\lfloor(n+1)z\rfloor$ do not explode, and suppose that, uniformly on compacts in $u$, with $N=n+1$ and $\bar m_r=m_r-e_r$,
--
--   $$
--   \frac{1}{N}\Big(\sum_{i<\lfloor N^2u\rfloor}g^{(n)}_{r,i}-N^2u\Big)\to b^A_r(u),\qquad
--   \frac{1}{N}\Big(\sum_{i<\lfloor N^2u\rfloor}(k^{(n)}_{r,i}-e_r)-N^2u\,\bar m_r\Big)\to b^S_r(u),
--   $$
--
--   with continuous limits vanishing at $0$. Put $\Gamma(u)=\sum_r\big(b^S_r(c_ru)-\bar m_r\,b^A_r(c_ru)\big)\in\mathbb R^2$, $\beta=\nu\cdot\Gamma$, $\gamma=\mu\cdot\Gamma$, $x_0=\nu\cdot z$, $w_0=\mu\cdot z$, and assume $\beta(u)/u\to0$ and that at a first zero $\tau>0$ of $x_0+\beta$ the function $x_0+\beta$ takes negative values in every right neighbourhood of $\tau$. Let $\sigma$ be the absorbed clock $\sigma^\prime=x_0+\beta(\sigma)$ (definition feedbackClock). Then, uniformly on compact time intervals,
--
--   $$
--   \Big(X_n(t),\,Y_n(t)+\int_0^tN\eta Y_n(s)ds\Big)\to\big(x_0+\beta(\sigma(t)),\,w_0+\gamma(\sigma(t))\big),\qquad Y_n(t)-Y_n(0)e^{-N\eta t}\to0,
--   $$
--
--   where $X_n(t)=\nu\cdot Z_n(Nt)/N$ and $Y_n(t)=\mu\cdot Z_n(Nt)/N$.
--
--   This is the pathwise (continuous-mapping) core of the diffusion limit: the slow mode follows the time-changed limiting noise, while the fast mode is slaved to it through an exponentially fast relaxation.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), https://doi.org/10.1002/9780470316658, Ch. 9 §2 Thm 2.1 (pp. 392–393); time-change arguments as in Ch. 6.

import Definitions.hex_fb.hex_91.Def_EthierKurtz_twoTypeKurtzPath
import Definitions.hex_6e.hex_4c.Def_EthierKurtz_feedbackClock
import Definitions.hex_74.hex_b8.Def_EthierKurtz_twoTypeMode

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
/-- Deterministic stability of the critical two-type random-time-change construction. If the
scaled gap walks and centred replacement walks of the `n`-th driver sequence converge uniformly
on compacts to continuous paths `bA r`, `bS r a`, and the resulting slow noise `β` grows
sublinearly and crosses (rather than touches) the absorbing level at its first hitting time,
and every construction is non-explosive, then the scaled slow mode and compensated fast mode converge uniformly on compacts to the
absorbed time-changed limit `(x₀ + β(σ t), w₀ + γ(σ t))`, and the fast mode collapses onto its
exponential initial layer uniformly on compacts. -/
theorem twoTypeKurtz_pathwise_limit
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (m : Matrix (Fin 2) (Fin 2) ℝ) (hmpos : ∀ i j, 0 < m i j)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η)
    (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0)
    (hν : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * ν j = 0)
    (hμ : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * μ j = -η * μ i)
    (z : Fin 2 → ℝ≥0)
    (D : ℕ → Fin 2 × ℕ → ℝ × (ℕ × ℕ)) (hpos : ∀ n p, 0 < (D n p).1)
    (hnonexp : ∀ n (u : ℝ≥0), ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState
      (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊) rate
      (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) j).time)
    (bA : Fin 2 → ℝ≥0 → ℝ) (bS : Fin 2 → Fin 2 → ℝ≥0 → ℝ)
    (hbA : ∀ r, Continuous (bA r)) (hbS : ∀ r a, Continuous (bS r a))
    (hbA0 : ∀ r, bA r 0 = 0) (hbS0 : ∀ r a, bS r a 0 = 0)
    (hconv : ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ U →
        ∀ r : Fin 2,
          |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, (D n (r, i)).1 -
              ((n + 1 : ℕ) : ℝ) ^ 2 * u) / (n + 1 : ℕ) - bA r u| < ε ∧
          ∀ a : Fin 2,
            |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊,
                ((if a = 0 then ((D n (r, i)).2.1 : ℝ) else ((D n (r, i)).2.2 : ℝ)) -
                  (if a = r then 1 else 0)) -
                ((n + 1 : ℕ) : ℝ) ^ 2 * u * (m r a - if a = r then 1 else 0)) / (n + 1 : ℕ) -
              bS r a u| < ε) :
    let d := ν 0 * μ 1 - μ 0 * ν 1
    let cc := fun r : Fin 2 => if r = 0 then rate 0 * μ 1 / d else -(rate 1 * μ 0 / d)
    let Γ := fun (a : Fin 2) (u : ℝ≥0) => ∑ r : Fin 2,
      (bS r a (Real.toNNReal (cc r * u)) -
        (m r a - if a = r then 1 else 0) * bA r (Real.toNNReal (cc r * u)))
    let β := fun u : ℝ≥0 => ∑ a : Fin 2, ν a * Γ a u
    let γ := fun u : ℝ≥0 => ∑ a : Fin 2, μ a * Γ a u
    let x₀ : ℝ := ν 0 * z 0 + ν 1 * z 1
    let w₀ : ℝ := μ 0 * z 0 + μ 1 * z 1
    Tendsto (fun u : ℝ≥0 => β u / u) atTop (𝓝 0) →
    (∀ τ : ℝ≥0, 0 < τ → x₀ + β τ = 0 → (∀ u < τ, 0 < x₀ + β u) →
      ∀ δ : ℝ≥0, 0 < δ → ∃ u, τ < u ∧ u < τ + δ ∧ x₀ + β u < 0) →
    let σ := feedbackClock x₀ β
    let Z := fun (n : ℕ) (t : ℝ≥0) (_ : Unit) =>
      twoTypeKurtzPath (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊) rate
        (fun r i => (D n (r, i)).1) (fun r i => (D n (r, i)).2) t
    (∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
        ‖(twoTypeMode ν n (Z n) t () • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (twoTypeMode μ n (Z n) t () +
            ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n (Z n) s.toNNReal ()) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
          ((x₀ + β (σ t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (w₀ + γ (σ t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ < ε) ∧
    (∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
        |twoTypeMode μ n (Z n) t () -
          twoTypeMode μ n (Z n) 0 () * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))| < ε) := by sorry
