-- Prove2me | Theorems.hex_40.hex_64.Thm_EthierKurtz_twoType_driver_coupling
-- name    : EthierKurtz.twoType_driver_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:48:45.035257+00:00
-- url     : https://prove2.me/theorems/406499ae-feca-4c99-a6af-2706cdc68923
-- title:
--   Almost-sure functional CLT coupling of the branching drivers
-- statement:
--   Let $\rho_0,\rho_1$ be laws on $\mathbb N^2$ with finite second moments, $\xi_r(k)=k-e_r$ the replacement vector of type $r$, $\bar m_r=\int\xi_r\,d\rho_r$ and $\Sigma_r=\mathrm{Cov}_{\rho_r}(\xi_r)$. There is one probability space carrying:
--
--   1. for each $n$, a family $(g^{(n)}_{r,i},k^{(n)}_{r,i})_{r,i}$ of independent pairs, $g$ unit-exponential and $k\sim\rho_r$ (law equal to the infinite product law);
--   2. six independent standard Brownian motions $B_{r,c}$ ($r\in\{0,1\}$, $c\in\{0,1,2\}$) with continuous paths;
--   3. matrices $M_r$ with $M_rM_r^{\mathsf T}=\Sigma_r$,
--
--   such that almost surely, for every $U\ge0$, with $N=n+1$,
--
--   $$
--   \sup_{u\le U}\Big|\frac{1}{N}\Big(\sum_{i<\lfloor N^2u\rfloor}g^{(n)}_{r,i}-N^2u\Big)-B_{r,0}(u)\Big|\to0,\qquad
--   \sup_{u\le U}\Big\|\frac{1}{N}\Big(\sum_{i<\lfloor N^2u\rfloor}\xi_r(k^{(n)}_{r,i})-N^2u\,\bar m_r\Big)-M_r\binom{B_{r,1}(u)}{B_{r,2}(u)}\Big\|\to0 .
--   $$
--
--   This is a Skorokhod-type strong form of Donsker's invariance principle for the driving random walks of a two-type branching process, with all scales $n$ coupled to the same Brownian limit.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), https://doi.org/10.1002/9780470316658, Ch. 9 §2 Thm 2.1 (pp. 392–393) via Donsker invariance principle and Skorokhod representation (Ch. 3, Thm 1.8; Ch. 5 §1).

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
/-- Strong (almost sure) functional central limit coupling for the drivers of the two-type
random-time-change construction. For each `n` the drivers `D n` are i.i.d. pairs
(unit-exponential gap, offspring vector with law `ρ r`) indexed by type `r` and step `i`; on a
single probability space they can be chosen together with six independent standard Brownian
motions so that, almost surely, the gap walks and the centred replacement walks, run for
`(n+1)² u` steps and divided by `n+1`, converge uniformly on compacts to the corresponding
Brownian motions (the replacement walk of type `r` to `M r` applied to a planar standard
Brownian motion, with `M r (M r)ᵀ` the covariance of the replacement vector). -/
theorem twoType_driver_coupling
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^2) (ρ i)) :
    let ξ := fun (r : Fin 2) (k : ℕ × ℕ) (a : Fin 2) =>
      (if a = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if a = r then 1 else 0)
    let mbar := fun (r a : Fin 2) => ∫ k, ξ r k a ∂ρ r
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (D : ℕ → Ω → (Fin 2 × ℕ → ℝ × (ℕ × ℕ)))
      (B : Fin 2 → Fin 3 → ℝ≥0 → Ω → ℝ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, Measurable (D n)) ∧
      (∀ n, Measure.map (D n) P =
        Measure.infinitePi (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1))) ∧
      (∀ r c, IsBrownianReal (B r c) P) ∧
      (∀ r c t, Measurable (B r c t)) ∧
      (∀ r c w, Continuous (fun t => B r c t w)) ∧
      iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P ∧
      (∀ r a b, ∑ c, M r a c * M r b c =
        ∫ k, ξ r k a * ξ r k b ∂ρ r - mbar r a * mbar r b) ∧
      (∀ᵐ w ∂P, ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ U →
        ∀ r : Fin 2,
          |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, (D n w (r, i)).1 -
              ((n + 1 : ℕ) : ℝ) ^ 2 * u) / (n + 1 : ℕ) - B r 0 u w| < ε ∧
          ∀ a : Fin 2,
            |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, ξ r (D n w (r, i)).2 a -
                ((n + 1 : ℕ) : ℝ) ^ 2 * u * mbar r a) / (n + 1 : ℕ) -
              ∑ c : Fin 2, M r a c * B r c.succ u w| < ε) := by sorry
