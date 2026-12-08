-- Prove2me | Theorems.hex_03.hex_6d.Thm_QChernoffMetric_eq_100
-- name    : QChernoffMetric.eq_100
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:57.772855+00:00
-- url     : https://prove2.me/theorems/036d914b-1cc8-536a-bbfb-77ce35f5ccda
-- title:
--   Eq. (100) — quantum Chernoff metric of single-mode Gaussian states (corrected: sign of φ in $\mathcal S(r,\phi)$)
-- statement:
--   For $\beta>0$ the quantum Chernoff metric (Eq. (40)) of the Gaussian states $\rho(\beta,\xi,r,\phi)$, $\xi=(q,p)$, is
--   $$ds^2_{QC}=\frac{d\beta^2}{32\sinh^2\frac\beta2}+\frac{dr^2+d\phi^2\sinh^22r}2+\frac{e^{-2r}dq_\phi^2+e^{2r}dp_\phi^2}2\tanh\frac\beta4,$$
--   with the rotated displacement differentials $(dq_\phi,dp_\phi)=(dq,dp)O_\phi$; the $(r,\phi)$ part does not depend on $\beta$.
--
--   Differences from the source:
--   - correction: squeezing operator S(r, φ) = exp[(r/2)(e^{−i2φ}a² − e^{i2φ}(a†)²)] (p. 14), stated to induce S_{r,φ} = O_φ D_r O_φᵗ (Eq. (87)) → S(r, φ) is the unitary with S†aS = a cosh r − e^{−2iφ} a† sinh r, i.e. exp[(r/2)(e^{2iφ}a² − e^{−2iφ}(a†)²)], so that ρ(β, ξ, r, φ) has covariance matrix γ_β O_φ D_{2r} O_φᵗ; reason: evidence: with the printed operator, S†q̂S ≈ q̂ − r(q̂ cos 2φ + p̂ sin 2φ), so S†ρ_βS has covariance γ_β(𝟙 + 2r[[cos 2φ, sin 2φ], [sin 2φ, −cos 2φ]]) + O(r²) = γ_β O_{−φ}D_{2r}O_{−φ}ᵗ, while (87) and every formula of Sec. VII ((91)-(102)) use γ_β O_φ D_{2r} O_φᵗ; flipping the sign of φ in the operator restores (87); excluded cases: none
--   - encoding: D(u) = exp[i(u₂q̂ − u₁p̂)], S(r, φ) exponentials of unbounded operators on the Fock space; ρ^s, tr for trace-class operators → Fock space ℓ²(ℕ); D, S unitaries characterized by their Heisenberg relations a D = D(a + (u₁ + iu₂)/√2), a S = S(a cosh r − e^{−2iφ}a† sinh r) in Fock matrix elements (unique up to a phase, which cancels in ρ); ρ^s by the continuous functional calculus; tr A = Σ_n ⟨n|A|n⟩; reason: these relations are the defining Heisenberg actions of the paper's unitaries; existence is asserted in clause (o) of eq_91; same states
--   - encoding: displacement vector ξ of ρ(β, ξ, r, φ) (Eqs. (84), (86)) → ρ(β, ξ, r, φ) := D(ξ)† S† ρ_β S D(ξ) literally (Eq. (86)), whose mean quadrature vector is −ξ under the convention of (84); reason: every formula depends on the displacements only through δ ↦ δᵗMδ (quadratic), so the sign is immaterial
--   - encoding: ds² = D(ρ, ρ − dρ) to order dρ² ("+ higher order terms", Eqs. (39)-(40)) → Tendsto (D(ρ, ρ − t·dρ))/t² as t → 0, t ≠ 0, for each fixed direction dρ; reason: the metric is by definition the second-order coefficient along a fixed direction; same quantity
--   - reading: rotated displacement variables (q_φ, p_φ) = (q, p)O_φ, and dq_φ, dp_φ → (dq_φ, dp_φ) := (dq, dp)O_φ (φ held fixed); reason: the reading consistent with (94) (δᵗA⁻¹δ = e^{−2r}u² + e^{2r}w² for (u, w) = δᵗO_φ) and with (101)
--   - encoding: min over s ∈ [0,1] → infimum ⨅ s ∈ [0,1] (Qchern, classicalQ); matrix powers by the Hermitian functional calculus with 0⁰ = 1; reason: footnote 3 says the min is properly an infimum; the infimum over [0,1] equals that over (0,1) whatever the 0⁰ convention
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (100), p. 15

import Mathlib
import Definitions.hex_6a.hex_c8.Def_QChernoffMetric_Gaussian

open Matrix Filter Topology

namespace QChernoffMetric

/-- **Eq. (100)** — quantum Chernoff metric of single-mode Gaussian states
(arXiv:0708.2343v2, p. 15). For `β > 0`, `ξ = (q, p)`, `r, φ` and every direction
`v = (dβ, dq, dp, dr, dφ)`, along `ρ(β − t dβ, ξ − t(dq, dp), r − t dr, φ − t dφ)`:
`1 − Q(ρ, ρ − dρ) = t² ds²_QC + o(t²)` with
`ds²_QC = dβ²/(32 sinh²(β/2)) + (dr² + dφ² sinh² 2r)/2 + ((e^{−2r}dq_φ² + e^{2r}dp_φ²)/2) tanh(β/4)`,
`(dq_φ, dp_φ) = (dq, dp)O_φ`. -/
theorem eq_100 (β : ℝ) (hβ : 0 < β) (ξ : Fin 2 → ℝ) (r φ : ℝ) (v : Fin 5 → ℝ) :
    Tendsto (fun t : ℝ => (1 - QchernOp (gaussState β ξ r φ) (gaussShift β ξ r φ t v)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (gaussQCForm β r φ v)) := by sorry

end QChernoffMetric
