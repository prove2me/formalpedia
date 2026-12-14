-- Prove2me | Theorems.hex_08.hex_bf.Thm_SpectralAmpFQ_eq_58_lambda_eff_scaling
-- name    : SpectralAmpFQ.eq_58_lambda_eff_scaling
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:59.281375+00:00
-- url     : https://prove2.me/theorems/08bfe732-1f2a-512c-ba88-bd32f9e4d3ee
-- title:
--   Eq. (58): $\lambda_{\mathrm{eff}}=O(\eta\Delta^{-1.5}+\eta^{1.5}\Delta^{-1})$ under the Section III assumptions
-- statement:
--   Fix constants $c_Z,c_\beta,c_E\ge0$ and $\Delta_0>0$. There is $C>0$, depending only on these, with the following property. Let $\eta\ge1$, $n_p\ge1$ with $N^{1/3}=2^{n_p}-1$, $\Omega>0$ and $\Delta^{-1}=N^{1/3}/\Omega^{1/3}$. Assume:
--   - the nuclear charges are nonnegative and $Z_{\mathrm{tot}}=\sum_\ell\zeta_\ell\le c_Z\eta$ (charge neutrality);
--   - $\beta_{\mathrm{nuc}}\le c_\beta\,\eta\,\Delta^{-1}$ (extensivity);
--   - $\Delta\le\Delta_0$;
--   - $E_0$ is at or above the ground-state energy of $H$ and $E_0\le c_E\eta$.
--
--   Then, with $E_{\mathrm{gap}}=E_0+\beta$,
--   $$\lambda_{\mathrm{eff}}=\sqrt{(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}}\le C\big(\eta\Delta^{-3/2}+\eta^{3/2}\Delta^{-1}\big).$$
--
--   Differences from the source:
--   - reading: λ_eff = O(η∆^{-1.5} + η^{1.5}∆^{-1}) → ∃ C > 0 depending only on c_Z, c_β, c_E, ∆₀, uniform over η ≥ 1, n_p ≥ 1, Ω > 0, the nuclei and E₀, under the hypothesis ∆ ≤ ∆₀; reason: uniform reading of O(·); ∆ must be bounded because E₀ = O(η) carries no ∆-dependence and √(λ_T·η) ≈ η∆^{-1} is not O(η∆^{-1.5}) as ∆ → ∞; the paper’s regime is the continuum limit ∆^{-1} → ∞ (p. 9)
--   - reading: charge neutrality, Z_tot = O(η) (Section III assumption) → hypotheses ζ_ℓ ≥ 0 and Σ_ℓ ζ_ℓ ≤ c_Z·η; reason: the paper states the Section III scalings as assumptions; nuclear charges are nonnegative
--   - generalization: E₀ = O(η), derived from E₀ < E_HF = O(η) (51)-(53) → hypothesis E₀ ≤ c_E·η only; reason: an upper bound is all the paper uses and all E_HF provides; weaker hypothesis
--   - generalization: β_nuc = O(η) (p. 9) → hypothesis β_nuc ≤ c_β·η·∆^{-1}, the form of Appendix A (p. 18, (A19)); reason: implied by β_nuc ≤ c·η when ∆ ≤ ∆₀ (take c_β = c·∆₀), so the Lean hypothesis is weaker; the ∆-uniform O(η) reading would be false for one nucleus per primitive cell, where β_nuc = ζ²λ_out grows like ∆^{-1}
--   - generalization: E₀ the ground-state energy of the η electrons (fermionic sector) → any real E₀ such that some normalized vector ψ of the full register space has Re⟨ψ|H|ψ⟩ ≤ E₀ (AboveGround, i.e. E₀ ≥ λ_min(H)); reason: the fermionic ground state is such a ψ, so the paper’s E₀ is included; avoids building the antisymmetrizer
--   - reading: N^{1/3} = 2^{n_p} − 1, η electrons → 1 ≤ η and 1 ≤ n_p; reason: the physical range; n_p = 1 is the one-point grid, where the bound is trivially true
--   - encoding: η electron registers (first quantization), physical states antisymmetric → operators on the full tensor product (ℂ^G)^{⊗η} as complex matrices indexed by Fin η → G; positions R_ℓ ∈ ℝ³ as Fin 3 → ℝ; n stands for N^{1/3}; reason: the identity holds on the full register space and restricts to every invariant sector; the paper writes all operators on the full register space
-- source:
--   arXiv:2607.15358v1, Eq. (58) (scaling of the effective 1-norm λeff, Section III), p. 9

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (58) (arXiv:2607.15358v1, Section III, p. 9). Under the Section III assumptions —
charge neutrality `0 ≤ Z_tot ≤ c_Z η` (nonnegative charges), an extensive nuclear shift
`β_nuc ≤ c_β η Δ⁻¹`, a ground-state energy `E₀ ≤ c_E η` (any `E₀` at or above the least energy of
`H`), and grid spacing `Δ ≤ Δ₀` — the effective normalization satisfies
`λ_eff = √((λ_SOS - E_gap) E_gap) = O(η Δ^{-1.5} + η^{1.5} Δ⁻¹)`, `E_gap = E₀ + β`,
`N^{1/3} = 2^{n_p} - 1`, with a constant depending only on `c_Z, c_β, c_E, Δ₀`. -/
theorem eq_58_lambda_eff_scaling (cZ cβ cE Δ₀ : ℝ) (hcZ : 0 ≤ cZ) (hcβ : 0 ≤ cβ) (hcE : 0 ≤ cE)
    (hΔ₀ : 0 < Δ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η np L : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (E₀ : ℝ),
      1 ≤ η → 1 ≤ np → 0 < Ω → (∀ ℓ, 0 ≤ ζ ℓ) → ∑ ℓ, ζ ℓ ≤ cZ * η →
      betaNuc (npGrid np) Ω ζ R ≤ cβ * η * invSpacing (npGrid np) Ω →
      spacing (npGrid np) Ω ≤ Δ₀ →
      AboveGround (Ham η (npGrid np) Ω ζ R) E₀ → E₀ ≤ cE * η →
      lamEff (lamSOS η np Ω (∑ ℓ, ζ ℓ)) (E₀ + shiftBeta η (npGrid np) Ω ζ R) ≤
        C * ((η : ℝ) * invSpacing (npGrid np) Ω ^ ((3 : ℝ) / 2)
          + (η : ℝ) ^ ((3 : ℝ) / 2) * invSpacing (npGrid np) Ω) := by sorry

end SpectralAmpFQ
