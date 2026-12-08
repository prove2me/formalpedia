-- Prove2me | Theorems.hex_1d.hex_32.Thm_SpectralAmpFQ_eq_C1_C2_jellium
-- name    : SpectralAmpFQ.eq_C1_C2_jellium
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:57.903343+00:00
-- url     : https://prove2.me/theorems/1d3258e8-4ed6-581a-af9a-157bcc459df4
-- title:
--   Eqs. (C1)-(C2): jellium $\lambda^{\mathrm{jell}}_{\mathrm{SOS}}=\lambda_T+\eta(\eta+1)\lambda_{\mathrm{out}}$ and SOS lower bound $-\beta$ with $\beta=O(\eta\Delta^{-1})$
-- statement:
--   Jellium (uniform electron gas, no nuclei).
--
--   (i) For $N^{1/3}=2^{n_p}-1$ and $\Omega>0$, the first line of (C1) (with $\lambda_{\tilde V_\nu}=\eta$, $\lambda_{\tilde X_{j,\nu}}=1$) equals
--   $$\frac{3\pi^2\eta}{2\Omega^{2/3}}(N^{1/3}-1)^2+\eta^2\sum_{\nu\in G_0}C_\nu+\eta\sum_{\nu\in G_0}C_\nu=\lambda_T+\eta(\eta+1)\lambda_{\mathrm{out}}.$$
--
--   (ii) For every odd $N^{1/3}$ and $\Omega>0$, with $\beta=\frac{\eta}{2\pi\Omega^{1/3}}\sum_{\nu\in G_0}\|\nu\|^{-2}$ (C2),
--   $$H_{\mathrm{UEG}}+\beta\mathbb I=\sum_{j,w}T_{j,w}^\dagger T_{j,w}+\sum_{\nu\in G_0}C_\nu\tilde V_\nu^{0\dagger}\tilde V^0_\nu+\sum_{j,\nu}C_\nu\tilde X_{j,\nu}^\dagger\tilde X_{j,\nu}\succeq0,$$
--   where $\tilde V^0_\nu$ is (28) without the nuclear term. So $-\beta$ lower-bounds $H_{\mathrm{UEG}}$.
--
--   (iii) There is a universal $c>0$ with $\beta\le c\,\eta\,\Delta^{-1}$.
--
--   Differences from the source:
--   - reading: "The lower bound is β = (η/(2πΩ^{1/3}))Σ_ν 1/‖ν‖²" → H_UEG + βI equals the sum of squares of (26) without nuclei and is positive semidefinite; reason: this is how the main text certifies −β as a lower bound; with no nuclei the SOS of (26) is the jellium certificate
--   - reading: remarks after (C1): same asymptotic scaling of λ^{(jellium)}_SOS and of λ_eff as Eqs. (50), (58) → not restated; reason: they are covered by the milestone Eq. (50) and the goal Eq. (58) at Z_tot = 0 (the remark’s "Eq. (50)" refers to (38)/(50))
--   - reading: β = O(η∆^{-1}) (O-notation) → an explicit universal constant c > 0, chosen before all parameters (η, odd N^{1/3}, Ω > 0); reason: the uniform reading of O(·) in the paper’s asymptotic statements; the constant must not depend on η, N or Ω
--   - encoding: X̃_{j,ν} = Σ_{p−ν∉G}|p−ν⟩⟨p|_j maps into momenta outside the register basis G → X̃_{j,ν} maps into the register space whose electron j carries a momentum in the box B = [−3(n−1)/2, 3(n−1)/2]³ ⊇ G − G₀ (other electrons compared as momenta); reason: only X̃†X̃ = Σ_{p∈G, p−ν∉G}|p⟩⟨p|_j enters, and it is the same for every codomain containing G − G₀ (the paper notes this on p. 6)
--   - encoding: η electron registers (first quantization), physical states antisymmetric → operators on the full tensor product (ℂ^G)^{⊗η} as complex matrices indexed by Fin η → G; positions R_ℓ ∈ ℝ³ as Fin 3 → ℝ; n stands for N^{1/3}; reason: the identity holds on the full register space and restricts to every invariant sector; the paper writes all operators on the full register space
-- source:
--   arXiv:2607.15358v1, Eqs. (C1)-(C2) (jellium SOS normalization and shift, Appendix C), p. 32

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eqs. (C1)-(C2) (arXiv:2607.15358v1, Appendix C, p. 32), jellium (no nuclei).
(i) For `N^{1/3} = 2^{n_p} - 1`: `λ^{(jellium)}_SOS` (first line of (C1), `λ_{Ṽ_ν} = η`) equals
`(3π²η/(2Ω^{2/3})) (N^{1/3} - 1)² + η² Σ C_ν + η Σ C_ν = λ_T + η(η + 1) λ_out`.
(ii) For every odd `N^{1/3}` and `Ω > 0`, with `β = (η/(2πΩ^{1/3})) Σ_{ν ∈ G₀} 1/‖ν‖²` (C2),
`H_UEG + βI = Σ_{j,w} T_{j,w}† T_{j,w} + Σ_ν C_ν Ṽ_ν† Ṽ_ν + Σ_{j,ν} C_ν X̃_{j,ν}† X̃_{j,ν}` (the SOS of
(26) without nuclear term), so `H_UEG + βI ⪰ 0` and `-β` lower-bounds `H_UEG`.
(iii) `β = O(η Δ⁻¹)` with a universal constant. -/
theorem eq_C1_C2_jellium :
    (∀ (η np : ℕ), 1 ≤ np → ∀ Ω : ℝ, 0 < Ω →
      lamSOSJell η np Ω =
          3 * Real.pi ^ 2 * η / (2 * Ω ^ ((2 : ℝ) / 3)) * (((npGrid np : ℕ) : ℝ) - 1) ^ 2
            + (η : ℝ) ^ 2 * ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν
            + (η : ℝ) * ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν ∧
      lamSOSJell η np Ω = lamT η (npGrid np) Ω + (η : ℝ) * ((η : ℝ) + 1) * lamOut (npGrid np) Ω) ∧
    (∀ (η n : ℕ), Odd n → ∀ Ω : ℝ, 0 < Ω →
      HamUEG η n Ω + ((betaJell η n Ω : ℝ) : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ) =
          (∑ j : Fin η, ∑ w : Fin 3, (Tjw η n Ω j w)ᴴ * Tjw η n Ω j w)
          + (∑ ν ∈ gridG0 n, ((Cnu Ω ν : ℝ) : ℂ) • ((Vtilde0 η n ν)ᴴ * Vtilde0 η n ν))
          + (∑ j : Fin η, ∑ ν ∈ gridG0 n,
              ((Cnu Ω ν : ℝ) : ℂ) • ((Xtilde η n j ν)ᴴ * Xtilde η n j ν)) ∧
      (HamUEG η n Ω + ((betaJell η n Ω : ℝ) : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ)).PosSemidef) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (η n : ℕ), Odd n → ∀ Ω : ℝ, 0 < Ω →
      betaJell η n Ω ≤ c * η * invSpacing n Ω) := by sorry

end SpectralAmpFQ
