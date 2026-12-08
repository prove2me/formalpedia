-- Prove2me | Theorems.hex_08.hex_7b.Thm_QChernoffMetric_interpolation
-- name    : QChernoffMetric.interpolation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:11.944418+00:00
-- url     : https://prove2.me/theorems/087b6187-250e-5a06-9f13-9fdbfb15c317
-- title:
--   Sec. V B interpolation — $ds^2_{QC}$ vs $\tfrac12ds^2_{BU}$: equal diagonal terms, same pure limit, equal near $\mathbb 1/d$ up to $O(\epsilon^4)$
-- statement:
--   Comparing (52) with (70) for $d\ge2$: (i) the diagonal ($d\lambda$) terms coincide: for $d\rho$ diagonal in the eigenbasis of a full-rank $\rho$, $ds^2_{QC}=\tfrac12ds^2_{BU}=\sum_i(d\lambda_i)^2/(8\lambda_i)$; (ii) for $i<j$ the coefficients $(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2$ and $(\lambda_i-\lambda_j)^2/(\lambda_i+\lambda_j)$ of $|(U^\dagger dU)_{ij}|^2$ have the same limit as $\lambda_j\to\delta_{1j}$; (iii) for $\lambda_i=1/d+\epsilon_i$, $\sum\epsilon_i=0$, $(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2=\tfrac12(\lambda_i-\lambda_j)^2/(\lambda_i+\lambda_j)+O(\|\epsilon\|^4)$, so $ds^2_{QC}=\tfrac12ds^2_{BU}$ up to terms of order $\epsilon^3$.
--
--   Differences from the source:
--   - reading: comparison of "the i < j (dλᵢ = 0) terms in (52) with those in (70) (the diagonal terms i = j coincide)" → coefficients of |(U†dU)ᵢⱼ|² for i < j and the dλ-diagonal directions of (47) vs (69); reason: what the paper compares
--   - reading: λᵢ = 1/d + ε_j (p. 11) → λᵢ = 1/d + εᵢ with Σ εᵢ = 0; reason: index misprint (notation); Σ λᵢ = 1 forces Σ εᵢ = 0
--   - generalization: "up to terms of order ε³" → error bounded by C‖ε‖⁴; reason: the difference equals (√λᵢ − √λⱼ)⁴/(2(λᵢ + λⱼ)) = O(‖ε‖⁴), which implies the printed order
--   - encoding: λⱼ → δ₁ⱼ → limit along the filter 𝓝 within the full-rank simplex at e₁; reason: the coefficients are defined on full-rank spectra
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Sec. V B interpolation (p. 11), p. 11

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

open Matrix Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Sec. V B interpolation** (arXiv:0708.2343v2, p. 11). Compare `ds²_QC` in the form (52)
with `ds²_BU` in the form (70), `d ≥ 2`.
(i) Diagonal terms coincide: for a full-rank `ρ = U diag(λ) U†` and a Hermitian `dρ` that is
diagonal in this eigenbasis (`Y = U† dρ U` diagonal, `Yᵢᵢ = dλᵢ`), the coefficient (47) equals one
half of the Bures coefficient (69): `ds²_QC = ½ ds²_BU = Σᵢ (dλᵢ)²/(8λᵢ)`.
(ii) For `i < j` the coefficients of `|(U†dU)ᵢⱼ|²`, `(√λᵢ − √λⱼ)²` in (52) and
`(λᵢ − λⱼ)²/(λᵢ + λⱼ)` in (70), have the same limit as the spectrum tends to the pure one
`λⱼ → δ₁ⱼ` (within the full-rank simplex): `ds²_QC → ds²_BU`.
(iii) Near `𝟙/d`, `λᵢ = 1/d + εᵢ` with `Σ εᵢ = 0`: `(√λᵢ − √λⱼ)² = ½ (λᵢ − λⱼ)²/(λᵢ + λⱼ) + O(‖ε‖⁴)`,
i.e. `ds²_QC = ½ ds²_BU` up to terms of order `ε³` (the error is in fact of order `ε⁴`). -/
theorem interpolation {d : ℕ} (hd : 2 ≤ d) :
    (∀ (U : Mat d) (lam : Fin d → ℝ) (X : Mat d), U ∈ unitaryGroup (Fin d) ℂ →
      (∀ i, 0 < lam i) → ∑ i, lam i = 1 → X.IsHermitian →
      (∀ i j, i ≠ j → (Uᴴ * X * U) i j = 0) →
        wyForm lam (Uᴴ * X * U) = (1 / 2 : ℝ) * buresForm lam (Uᴴ * X * U) ∧
          wyForm lam (Uᴴ * X * U) = ∑ i, ‖(Uᴴ * X * U) i i‖ ^ 2 / (8 * lam i)) ∧
    (∀ i j : Fin d, i < j →
      Tendsto (fun lam : Fin d → ℝ =>
          (Real.sqrt (lam i) - Real.sqrt (lam j)) ^ 2 - (lam i - lam j) ^ 2 / (lam i + lam j))
        (𝓝[{lam | (∀ k, 0 < lam k) ∧ ∑ k, lam k = 1}] (Pi.single ⟨0, by omega⟩ 1)) (𝓝 0)) ∧
    (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε : Fin d → ℝ, ∑ k, ε k = 0 → ‖ε‖ < δ →
      ∀ i j : Fin d, i < j →
        let lam : Fin d → ℝ := fun k => 1 / d + ε k
        |(Real.sqrt (lam i) - Real.sqrt (lam j)) ^ 2 -
            (1 / 2 : ℝ) * ((lam i - lam j) ^ 2 / (lam i + lam j))| ≤ C * ‖ε‖ ^ 4) := by sorry

end QChernoffMetric
