-- Prove2me | Theorems.hex_38.hex_d5.Thm_SpectralAmpFQ_eq_48_49_lambdaT_lambdaOut_scaling
-- name    : SpectralAmpFQ.eq_48_49_lambdaT_lambdaOut_scaling
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:55.706211+00:00
-- url     : https://prove2.me/theorems/38d52717-dae5-5583-8482-4e9a03650d4e
-- title:
--   Eqs. (48)-(49): $\lambda_T=O(\eta\Delta^{-2})$ and $\lambda_{\mathrm{out}}=O(\Delta^{-1})$
-- statement:
--   There are universal constants $c>0$ such that for every $\eta$, every odd $N^{1/3}$ and every $\Omega>0$, with $\Delta^{-1}=N^{1/3}/\Omega^{1/3}$:
--   $$\lambda_T=\frac{3\pi^2}{2}\frac{\eta(N^{1/3}-1)^2}{\Omega^{2/3}}\le c\,\eta\,\Delta^{-2}\quad(48),\qquad\lambda_{\mathrm{out}}=\sum_{\nu\in G_0}\frac{1}{2\pi\Omega^{1/3}\|\nu\|^2}\le c\,\Delta^{-1}\quad(49).$$
--
--   Differences from the source:
--   - reading: λ_T = O(η∆^{-2}), λ_out = O(∆^{-1}) (O-notation) → an explicit universal constant c > 0, chosen before all parameters (η, odd N^{1/3}, Ω > 0); reason: the uniform reading of O(·) in the paper’s asymptotic statements; the constant must not depend on η, N or Ω
-- source:
--   arXiv:2607.15358v1, Eqs. (48)-(49) (scaling of λT and λout), p. 8

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eqs. (48)-(49) (arXiv:2607.15358v1, p. 8). `λ_T = O(η Δ⁻²)` and `λ_out = O(Δ⁻¹)`, with
constants uniform in `η`, odd `N^{1/3}` and `Ω > 0` (`Δ⁻¹ = N^{1/3}/Ω^{1/3}`). -/
theorem eq_48_49_lambdaT_lambdaOut_scaling :
    (∃ c : ℝ, 0 < c ∧ ∀ (η n : ℕ), Odd n → ∀ Ω : ℝ, 0 < Ω →
      lamT η n Ω ≤ c * η * invSpacing n Ω ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Odd n → ∀ Ω : ℝ, 0 < Ω →
      lamOut n Ω ≤ c * invSpacing n Ω) := by sorry

end SpectralAmpFQ
