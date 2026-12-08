-- Prove2me | Theorems.hex_02.hex_92.Thm_SustainedComplexity_lemma_S2
-- name    : SustainedComplexity.lemma_S2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:01.024555+00:00
-- url     : https://prove2.me/theorems/029275ec-9d5a-5e44-9884-0c9823cbc21e
-- title:
--   Lemma S2 — perturbed simple eigenvalues of a normal operator: unique, analytic, Lipschitz with L = 1/(1 − 4η/∆)
-- statement:
--   Let $H^{\rm unp}$ be normal with eigenvalues $\{E^{\rm unp}_\mu\}$ separated by $\Delta$. For every $0<\eta<\Delta/4$ and every operator $V$ with $\|V\|_{\rm op}\le\eta$, $H(V)=H^{\rm unp}+V$ has a unique non-degenerate analytic eigenvalue $E_\mu(V)$ with $|E_\mu(V)-E^{\rm unp}_\mu|<\Delta/4$. Moreover, for $\|V_1\|_{\rm op}\le\|V_2\|_{\rm op}\le\eta$, $|E_\mu(V_1)-E_\mu(V_2)|\le L\|V_1-V_2\|_{\rm op}$ with $L=1/(1-4\eta/\Delta)$ (Eq. (59)).
--
--   Differences from the source:
--   - encoding: H^unp normal with eigenvalues {E^unp_μ} separated by ∆ → an orthonormal eigenbasis of H^unp with eigenvalues pairwise at distance ≥ ∆; reason: a matrix is normal iff it has an orthonormal eigenbasis (spectral theorem); ∆ > 0 follows from 0 < η < ∆/4
--   - reading: a unique non-degenerate analytic eigenvalue E_μ(V) with |E_μ(V) − E^unp_μ| < ∆/4 → E_μ(V) is the only eigenvalue of H^unp + V in the open disc of radius ∆/4 about E^unp_μ, has algebraic multiplicity 1 (charpoly root multiplicity), and V ↦ E_μ(V) is complex analytic near every V with ‖V‖_op ≤ η; reason: the proof (Riesz projection, rank one) gives exactly this
--   - encoding: operators with the operator norm → continuous linear maps of ℂ^ι with the operator norm; reason: finite-dimensional; same norm
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S2, SM p. 12 (PDF 21)

import Mathlib

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S2.** arXiv:2609.26885v2, Lemma S2, SM p. 12 (PDF 21).

Let `H^unp` be normal, given by an orthonormal eigenbasis `u` with eigenvalues `E^unp_μ` that are
pairwise separated by `∆` (`|E^unp_μ − E^unp_ν| ≥ ∆` for `μ ≠ ν`). For every `0 < η < ∆/4` there
are functions `E_μ(·)` of the perturbation such that, for every operator `V` with `‖V‖_op ≤ η`,
`H(V) = H^unp + V` has exactly one eigenvalue in the open disc of radius `∆/4` around `E^unp_μ`,
namely `E_μ(V)`, and it is non-degenerate (algebraic multiplicity one); `E_μ` is analytic in `V`
(near every `V` with `‖V‖_op ≤ η`); and for all `V₁, V₂` with `‖V₁‖_op ≤ ‖V₂‖_op ≤ η`,
`|E_μ(V₁) − E_μ(V₂)| ≤ L ‖V₁ − V₂‖_op` with `L = 1/(1 − 4η/∆)` (Eq. (59)).
Operators are continuous linear maps of `ℂ^ι` with the operator norm. -/
theorem lemma_S2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hunp : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (Eunp : ι → ℂ)
    (hu : ∀ μ, Hunp (u μ) = Eunp μ • u μ) (Δ : ℝ)
    (hsep : ∀ μ ν, μ ≠ ν → Δ ≤ ‖Eunp μ - Eunp ν‖) (η : ℝ) (hη : 0 < η) (hηΔ : η < Δ / 4) :
    ∃ Ef : ι → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) → ℂ, ∀ μ,
      AnalyticOnNhd ℂ (Ef μ) (Metric.closedBall 0 η) ∧
      (∀ V : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι, ‖V‖ ≤ η →
        ‖Ef μ V - Eunp μ‖ < Δ / 4 ∧
        Module.End.HasEigenvalue
          ((Hunp + V : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
            EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (Ef μ V) ∧
        (LinearMap.charpoly
          ((Hunp + V : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
            EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)).rootMultiplicity (Ef μ V) = 1 ∧
        ∀ z : ℂ, ‖z - Eunp μ‖ < Δ / 4 →
          Module.End.HasEigenvalue
            ((Hunp + V : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
              EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) z → z = Ef μ V) ∧
      ∀ V₁ V₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι, ‖V₁‖ ≤ ‖V₂‖ → ‖V₂‖ ≤ η →
        ‖Ef μ V₁ - Ef μ V₂‖ ≤ (1 / (1 - 4 * η / Δ)) * ‖V₁ - V₂‖ := by sorry

end SustainedComplexity
