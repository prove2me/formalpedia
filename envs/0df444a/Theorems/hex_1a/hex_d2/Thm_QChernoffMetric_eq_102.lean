-- Prove2me | Theorems.hex_1a.hex_d2.Thm_QChernoffMetric_eq_102
-- name    : QChernoffMetric.eq_102
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:02.895612+00:00
-- url     : https://prove2.me/theorems/1ad2288a-acde-5a22-84b6-ccc44d12f593
-- title:
--   Eq. (102) — one-half the Bures metric on mixed single-mode Gaussian states and its limits $\beta\to\infty$, $\beta\to0$ (corrected: sign of φ in $\mathcal S(r,\phi)$)
-- statement:
--   For $\beta>0$, one-half the Bures metric of the Gaussian states is
--   $$ds^2_{CC}=\frac{d\beta^2}{32\sinh^2\frac\beta2}+\frac{e^{-2r}dq_\phi^2+e^{2r}dp_\phi^2}4\tanh\frac\beta2+\frac{dr^2+d\phi^2\sinh^22r}4(1+\mathrm{sech}\,\beta),$$
--   i.e. the second-order coefficient of $\tfrac12[1-F(\rho,\rho-d\rho)]$. Along $d\beta=0$, $ds^2_{CC}\to\tfrac12ds^2_{QC}$ as $\beta\to\infty$; near $\beta=0$ the metrics (100) and (102) coincide up to first order in $\beta$.
--
--   Differences from the source:
--   - correction: squeezing operator S(r, φ) = exp[(r/2)(e^{−i2φ}a² − e^{i2φ}(a†)²)] (p. 14), stated to induce S_{r,φ} = O_φ D_r O_φᵗ (Eq. (87)) → S(r, φ) is the unitary with S†aS = a cosh r − e^{−2iφ} a† sinh r, i.e. exp[(r/2)(e^{2iφ}a² − e^{−2iφ}(a†)²)], so that ρ(β, ξ, r, φ) has covariance matrix γ_β O_φ D_{2r} O_φᵗ; reason: evidence: with the printed operator, S†q̂S ≈ q̂ − r(q̂ cos 2φ + p̂ sin 2φ), so S†ρ_βS has covariance γ_β(𝟙 + 2r[[cos 2φ, sin 2φ], [sin 2φ, −cos 2φ]]) + O(r²) = γ_β O_{−φ}D_{2r}O_{−φ}ᵗ, while (87) and every formula of Sec. VII ((91)-(102)) use γ_β O_φ D_{2r} O_φᵗ; flipping the sign of φ in the operator restores (87); excluded cases: none
--   - encoding: D(u) = exp[i(u₂q̂ − u₁p̂)], S(r, φ) exponentials of unbounded operators on the Fock space; ρ^s, tr for trace-class operators → Fock space ℓ²(ℕ); D, S unitaries characterized by their Heisenberg relations a D = D(a + (u₁ + iu₂)/√2), a S = S(a cosh r − e^{−2iφ}a† sinh r) in Fock matrix elements (unique up to a phase, which cancels in ρ); ρ^s by the continuous functional calculus; tr A = Σ_n ⟨n|A|n⟩; reason: these relations are the defining Heisenberg actions of the paper's unitaries; existence is asserted in clause (o) of eq_91; same states
--   - encoding: displacement vector ξ of ρ(β, ξ, r, φ) (Eqs. (84), (86)) → ρ(β, ξ, r, φ) := D(ξ)† S† ρ_β S D(ξ) literally (Eq. (86)), whose mean quadrature vector is −ξ under the convention of (84); reason: every formula depends on the displacements only through δ ↦ δᵗMδ (quadratic), so the sign is immaterial
--   - encoding: ds² = D(ρ, ρ − dρ) to order dρ² ("+ higher order terms", Eqs. (39)-(40)) → Tendsto (D(ρ, ρ − t·dρ))/t² as t → 0, t ≠ 0, for each fixed direction dρ; reason: the metric is by definition the second-order coefficient along a fixed direction; same quantity
--   - reading: "the metric induced by the local measure … is given by one-half the Bures metric" (102) → the second-order coefficient of ½[1 − F(ρ, ρ − t dρ)] (Bures level, as in the last equality of (71)); reason: the paper computes (102) as one-half the Bures metric; D_CC is not defined by the paper for infinite-dimensional POVMs
--   - reading: "ds²_CC → ½ ds²_QC as β → ∞ along the lines dβ = 0" → for every direction with dβ = 0, ds²_CC − ½ ds²_QC → 0 as β → ∞; reason: convergence of the metric coefficients (both forms have finite limits)
--   - reading: "coincide up to first order in β" (β ≈ 0) → |ds²_CC − ds²_QC| ≤ C β²(dq² + dp² + dr² + dφ²) for 0 < β ≤ 1, C depending on r, φ; reason: the dβ² terms are identical; the other coefficients differ by O(β²)
--   - reading: dq_φ, dp_φ → (dq, dp)O_φ; reason: as in Eq. (100)
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (102), p. 15

import Mathlib
import Definitions.hex_6a.hex_c8.Def_QChernoffMetric_Gaussian

open Matrix Filter Topology

namespace QChernoffMetric

/-- **Eq. (102)** — one-half the Bures metric on mixed single-mode Gaussian states
(arXiv:0708.2343v2, p. 15).
(i) For `β > 0`, `ξ, r, φ` and every direction `v = (dβ, dq, dp, dr, dφ)`:
`½[1 − F(ρ, ρ − dρ)] = t² ds²_CC + o(t²)` with
`ds²_CC = dβ²/(32 sinh²(β/2)) + ((e^{−2r}dq_φ² + e^{2r}dp_φ²)/4) tanh(β/2) + ((dr² + dφ² sinh² 2r)/4)(1 + sech β)`.
(ii) Along `dβ = 0`, `ds²_CC − ½ ds²_QC → 0` as `β → ∞` (`ds²_CC → ½ ds²_QC` towards the pure states).
(iii) Near `β = 0` the two metrics (100) and (102) coincide up to first order in `β`:
`|ds²_CC − ds²_QC| ≤ C β² (dq² + dp² + dr² + dφ²)` for `0 < β ≤ 1`. -/
theorem eq_102 :
    (∀ (β : ℝ) (ξ : Fin 2 → ℝ) (r φ : ℝ) (v : Fin 5 → ℝ), 0 < β →
      Tendsto (fun t : ℝ =>
          (1 / 2 : ℝ) * (1 - fidOp (gaussState β ξ r φ) (gaussShift β ξ r φ t v)) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (gaussCCForm β r φ v))) ∧
    (∀ (r φ : ℝ) (v : Fin 5 → ℝ), v 0 = 0 →
      Tendsto (fun β : ℝ => gaussCCForm β r φ v - (1 / 2 : ℝ) * gaussQCForm β r φ v) atTop (𝓝 0)) ∧
    (∀ r φ : ℝ, ∃ C : ℝ, ∀ β ∈ Set.Ioc (0 : ℝ) 1, ∀ v : Fin 5 → ℝ,
      |gaussCCForm β r φ v - gaussQCForm β r φ v| ≤
        C * β ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2)) := by sorry

end QChernoffMetric
