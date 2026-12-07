-- Prove2me | Theorems.hex_32.hex_e4.Thm_BosonicChannelCLT_Main_cushen_hudson_recovery
-- name    : BosonicChannelCLT.Main.cushen_hudson_recovery
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:05.164801+00:00
-- url     : https://prove2.me/theorems/32e4e974-cbaf-5be2-9529-e2c0033af614
-- title:
--   Recovery of the Cushen–Hudson quantum CLT from Theorem 1
-- statement:
--   Let $\rho$ be a centered single-mode state with finite second-order moment, $\operatorname{Tr}[\rho a^\dagger a]<\infty$. Then:
--
--   1. the replacement channel $\mathcal N_\rho$ satisfies the hypotheses of Theorem 1;
--   2. Eq. (13) applied to $\mathcal N_\rho$ gives $X=0$ and $Y=\gamma(\rho)$;
--   3. there is a state $\rho_G$ with $\chi_{\rho_G}(z)=\exp(-\tfrac14\xi(z)^\top\gamma(\rho)\xi(z))$, the centered Gaussian state with the covariance matrix of $\rho$, such that the Gaussification of $\mathcal N_\rho$ (the Gaussian channel with the matrices $X$, $Y$ of Eq. (13)) is the replacement channel $\mathcal N_{\rho_G}$ with output $\rho_G$, and
--   $$\big\|\rho^{\boxplus n}-\rho_G\big\|_1\longrightarrow0\qquad(n\to\infty).$$
--
--   This is the single-mode Cushen–Hudson quantum CLT, which the paper obtains as the special case of Theorem 1 for replacement channels.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
--   - reading: ρ_G, the Gaussification of ρ → a state σ with χ_σ(z) = exp(−¼ξ(z)ᵀγ(ρ)ξ(z)); reason: Eq. (4) with d = 0 and γ = γ(ρ); its existence is part of the conclusion
--   - reading: all assumptions of Theorem 1 are satisfied (asserted in the text) → explicit conclusion CLTHypotheses (replaceCh ρ); reason: the paper states it in the text
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, CLT for bosonic quantum channels, pp. 4–5

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Recovery of the Cushen–Hudson quantum CLT** (arXiv:2605.16782v1, CLT for bosonic quantum
channels, pp. 4–5). Let `ρ` be a centered single-mode state with finite second-order moment. Then
the replacement channel `N_ρ` satisfies the hypotheses of Theorem 1, Eq. (13) gives `X = 0` and
`Y = γ(ρ)`, the Gaussification of `N_ρ` is the replacement channel `N_{ρ_G}` with output the
centered Gaussian state `ρ_G` with covariance matrix `γ(ρ)`, and `ρ^{⊞n}` converges in trace norm
to `ρ_G`. -/
theorem cushen_hudson_recovery (ρ : Matrix ℕ ℕ ℂ) (hρ : IsState ρ) (hc : IsCentered ρ)
    (h2 : moment 2 ρ < ∞) :
    CLTHypotheses (replaceCh ρ) ∧ gaussX (replaceCh ρ) = 0 ∧ gaussY (replaceCh ρ) = covMat ρ ∧
    ∃ σ : Matrix ℕ ℕ ℂ, IsState σ ∧
      (∀ z : ℂ, chi σ z =
        Complex.exp (-(1 / 4 : ℂ) * (((xi z) ⬝ᵥ ((covMat ρ).mulVec (xi z)) : ℝ) : ℂ))) ∧
      IsGaussianChannelWith (gaussX (replaceCh ρ)) (gaussY (replaceCh ρ)) (replaceCh σ) ∧
      Tendsto (fun n : ℕ => traceNorm (stateConv ρ n - σ)) atTop (𝓝 0) := by sorry

end BosonicChannelCLT.Main
