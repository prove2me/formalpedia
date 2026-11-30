-- Prove2me | Theorems.hex_26.hex_63.Thm_EthierKurtz_twoType_fdd_unique
-- name    : EthierKurtz.twoType_fdd_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:42:48.359931+00:00
-- url     : https://prove2.me/theorems/26634aac-0ac6-538f-9451-e3f2a90f96f5
-- title:
--   Uniqueness for the two-type branching martingale problem
-- statement:
--   Let $\lambda_0,\lambda_1>0$ and let $\rho_0,\rho_1$ be offspring laws on $\mathbb N^2$ with finite first moments, each having a positive mean number of offspring of both types. For a finitely supported $f:\mathbb N^2\to\mathbb R$ let
--
--   $$
--   Gf(z)=\lambda_0 z_1\int\big(f(z-e_0+k)-f(z)\big)\rho_0(dk)+\lambda_1 z_2\int\big(f(z-e_1+k)-f(z)\big)\rho_1(dk)
--   $$
--
--   be the two-type replacement generator. Let $Z$ (on $(\Omega,P)$) and $Z^\prime$ (on $(\Omega^\prime,P^\prime)$) be measurable càdlàg $\mathbb N^2$-valued processes solving the natural-past martingale problem for $G$ (the predicate IsTwoTypeBranching), both started from the same deterministic state $z_0$. Then for every $k$ and all times $t_1,\dots,t_k\ge0$,
--
--   $$
--   \mathrm{Law}_P\big(Z(t_1),\dots,Z(t_k)\big)=\mathrm{Law}_{P^\prime}\big(Z^\prime(t_1),\dots,Z^\prime(t_k)\big).
--   $$
--
--   This well-posedness statement is what allows one to replace the given branching processes by any convenient realization with the same law, for instance one coupled to a Brownian limit.
--
--   **Formalization Note** The times $t_i$ are arbitrary (unsorted, possibly repeated); the laws are image measures on $\mathrm{Fin}\,k\to\mathbb N\times\mathbb N$.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), https://doi.org/10.1002/9780470316658; uniqueness of the martingale problem for the generator (2.1) of Ch. 9 §2 (used implicitly in the proof of Thm 2.1, pp. 392–393); cf. Ch. 4 §4 (uniqueness of martingale problems and finite-dimensional distributions).

import Definitions.hex_02.hex_47.Def_EthierKurtz_IsTwoTypeBranching

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

namespace EthierKurtz
/-- Uniqueness for the two-type branching martingale problem: two solutions started from the
same deterministic state have the same finite-dimensional distributions. -/
theorem twoType_fdd_unique
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i))
    (hmpos : ∀ i, 0 < ∫ k, (k.1 : ℝ) ∂ρ i ∧ 0 < ∫ k, (k.2 : ℝ) ∂ρ i)
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZ : IsTwoTypeBranching rate ρ P Z) (hZ' : IsTwoTypeBranching rate ρ P' Z')
    (z₀ : ℕ × ℕ) (h₀ : ∀ w, Z 0 w = z₀) (h₀' : ∀ w, Z' 0 w = z₀)
    (k : ℕ) (t : Fin k → ℝ≥0) :
    Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P' := by sorry
