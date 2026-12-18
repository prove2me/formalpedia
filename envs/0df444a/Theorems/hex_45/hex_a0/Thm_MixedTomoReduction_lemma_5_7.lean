-- Prove2me | Theorems.hex_45.hex_a0.Thm_MixedTomoReduction_lemma_5_7
-- name    : MixedTomoReduction.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:19.084483+00:00
-- url     : https://prove2.me/theorems/45a0454c-0ec9-5a22-8507-5f3cf1facce6
-- title:
--   First moment of the GPS estimator on a symmetric state: $\mathbf E[\hat\sigma_v]=(\psi_{\mathrm{sym}})_1$
-- statement:
--   Let $n,d\ge1$ and let $\psi_{\mathrm{sym}}$ be a mixed state on $\vee^n\mathbb C^d$. If $|v\rangle$ is the outcome of Hayashi's measurement on $\psi_{\mathrm{sym}}$, then
--   $$\mathbf E[\hat\sigma_v]=(\psi_{\mathrm{sym}})_1,\qquad(\psi_{\mathrm{sym}})_1=\operatorname{tr}_{2\dots n}(\psi_{\mathrm{sym}}).$$
--
--   Applied to $|\psi\rangle\langle\psi|^{\otimes n}$ and to the quasi-purified states $\tau_\lambda(\rho)$ it gives Theorems 1.5 and 6.3.
--
--   Differences from the source:
--   - encoding: ψ_sym a mixed state on ∨ⁿℂᵈ → a density matrix with Π_sym ψ = ψ; reason: equivalent for PSD operators
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 33, Lemma 5.7

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 5.7 (p. 33): `E[σ̂_v] = (ψ_sym)₁`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_5_7 (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (ψ : Op (Word (Fin d) n))
    (hψ : IsSymState n ψ) :
    hayashiMean n ψ (gpsEst n) = marginal1 ψ := by sorry

end MixedTomoReduction
