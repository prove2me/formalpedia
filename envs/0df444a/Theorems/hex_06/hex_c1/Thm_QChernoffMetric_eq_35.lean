-- Prove2me | Theorems.hex_06.hex_c1.Thm_QChernoffMetric_eq_35
-- name    : QChernoffMetric.eq_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:58.783842+00:00
-- url     : https://prove2.me/theorems/06c16d80-b4ad-5d66-9876-e7bf7d7fdfdf
-- title:
--   Eq. (35) — unanimity vote: $P_e^{loc}=\pi_1F^N$ and $D_{CC}=-\log F=D_{QC}$ when $\rho_0$ is pure
-- statement:
--   Let $\rho_0=|\psi\rangle\langle\psi|$ be pure and $\rho_1$ any density matrix. Measuring $E_0=\rho_0$, $E_1=\mathbb 1-\rho_0$ on each of $N\ge1$ copies and accepting $H_0$ iff all outcomes are $0$ (unanimity vote) gives, for priors $\pi_0,\pi_1$, $P_e^{loc}=\pi_1p_1^N(0)=\pi_1[\mathrm{tr}(\rho_0\rho_1)]^N=\pi_1[F(\rho_0,\rho_1)]^N$, and $D_{CC}(\rho_0,\rho_1)=-\log F(\rho_0,\rho_1)=D_{QC}(\rho_0,\rho_1)$.
--
--   Differences from the source:
--   - encoding: P_e^loc of the unanimity vote → π₀ P₀(b ≠ 0) + π₁ P₁(b = 0) over outcome strings b ∈ {0,1}^N of i.i.d. repetitions of the POVM (ρ₀, 𝟙 − ρ₀), N ≥ 1, π₀, π₁ ≥ 0, π₀ + π₁ = 1; reason: the error probability of the stated decision rule; the first term vanishes since p₀(1) = 0
--   - encoding: D_QC = −log Q, D_CC = −log QCC (Eqs. (27), (32)) → −Real.log of the coefficient inside the second-order limits; EReal-valued negLogE (+∞ at 0) elsewhere; reason: near t = 0 the coefficient tends to 1 > 0, so Real.log is evaluated at positive arguments; negLogE gives +∞ for orthogonal supports as the paper does
--   - encoding: D_CC maximizes the exponent over all single-copy generalized measurements {E_b}_{b=1}^M (Eq. (32)) → QCC = infimum over all POVMs with any finite number M of outcomes (Σ M, POVM d M) of the classical coefficient; reason: the definition (32) itself; no restriction on M or to projective measurements
--   - encoding: min over s ∈ [0,1] → infimum ⨅ s ∈ [0,1] (Qchern, classicalQ); matrix powers by the Hermitian functional calculus with 0⁰ = 1; reason: footnote 3 says the min is properly an infimum; the infimum over [0,1] equals that over (0,1) whatever the 0⁰ convention
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (35), p. 7

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

open Matrix
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eq. (35)** (arXiv:0708.2343v2, p. 7). Let `ρ₀ = |ψ⟩⟨ψ|` be pure and `ρ₁` any density
matrix. (i) For every `N ≥ 1` and priors `π₀, π₁ ≥ 0`, `π₀ + π₁ = 1`, the unanimity-vote protocol —
measure `E₀ = ρ₀`, `E₁ = 𝟙 − ρ₀` on each of the `N` copies and accept `H₀` iff all outcomes are
`0` — has error probability `P_e^loc = π₀ P₀(b ≠ 0) + π₁ P₁(b = 0) = π₁ [tr(ρ₀ρ₁)]^N`, and
`tr(ρ₀ρ₁) = F(ρ₀, ρ₁)`; (ii) `D_CC(ρ₀, ρ₁) = −log F(ρ₀, ρ₁) = D_QC(ρ₀, ρ₁)` (in `EReal`, `+∞`
when `F = 0`). -/
theorem eq_35 {d : ℕ} (ψ : Fin d → ℂ) (hψ : vnorm2 ψ = 1) (ρ₁ : Mat d) (h₁ : IsDensity ρ₁) :
    (∀ (N : ℕ), 1 ≤ N → ∀ (π₀ π₁ : ℝ), 0 ≤ π₀ → 0 ≤ π₁ → π₀ + π₁ = 1 →
      ∀ (E : POVM d 2), E.E 0 = pureState ψ → E.E 1 = 1 - pureState ψ →
        π₀ * ∑ b ∈ Finset.univ.filter (fun b : Fin N → Fin 2 => b ≠ 0), stringProb E (pureState ψ) b +
          π₁ * stringProb E ρ₁ (0 : Fin N → Fin 2) =
          π₁ * (trace (pureState ψ * ρ₁)).re ^ N) ∧
    (trace (pureState ψ * ρ₁)).re = fid (pureState ψ) ρ₁ ∧
    DCC (pureState ψ) ρ₁ = negLogE (fid (pureState ψ) ρ₁) ∧
    DQC (pureState ψ) ρ₁ = negLogE (fid (pureState ψ) ρ₁) := by sorry

end QChernoffMetric
