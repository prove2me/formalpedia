-- Prove2me | Theorems.hex_1d.hex_05.Thm_PvsNP_prime_power_cartier_section_preserves_linear_degree_cap
-- name    : PvsNP.prime_power_cartier_section_preserves_linear_degree_cap
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:06:21.442479+00:00
-- url     : https://prove2.me/theorems/1d05e356-0262-5d9d-8488-7a1f02bbdb84
-- title:
--   A prime-power Cartier section preserves a degree cap linear in precision
-- statement:
--   Over residues modulo p^(k+1), represent a rational series with denominator Q^(2(k+1)). Every base-p Cartier section has the same denominator and a numerator given by the displayed finite sum. If the initial numerator is bounded by 2(k+1) times the coordinate degree bounds of Q, the same bound holds for the new numerator.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

open MvPowerSeries

theorem PvsNP.prime_power_cartier_section_preserves_linear_degree_cap {σ : Type} {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p ≠ 0)
    (d : σ →₀ ℕ) (digits : ∀ i, d i < p)
    (P Q Inv : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (inverse : Q * Inv = 1)
    (cap : σ → ℕ)
    (num : ∀ n i, (2 * (k + 1)) * cap i < n i → coeff n P = 0)
    (den : ∀ n i, cap i < n i → coeff n Q = 0) :
    let sectionAt : MvPowerSeries σ (ZMod (p ^ (k + 1))) →
        MvPowerSeries σ (ZMod (p ^ (k + 1))) :=
      fun S n => coeff (p • n + d) S
    let M := 2 * (k + 1)
    let e := (M + p - 1) / p
    let Δ := Q ^ p - expand p hp Q
    let next := ∑ j ∈ Finset.range (k + 1), C (((e - 1 + j).choose j : ℕ) : ZMod (p ^ (k + 1))) *
      sectionAt (P * Q ^ (p * e - M) * (-Δ) ^ j) * Q ^ (M - (e + j))
    sectionAt (P * Inv ^ M) = next * Inv ^ M ∧
      ∀ n i, M * cap i < n i → coeff n next = 0 := by sorry
