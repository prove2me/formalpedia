-- Prove2me | Theorems.hex_25.hex_4e.Thm_QChernoffMetric_eq_78_79
-- name    : QChernoffMetric.eq_78_79
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:49.761152+00:00
-- url     : https://prove2.me/theorems/254e5578-ae5a-555b-99f9-d651d371f8a9
-- title:
--   Eqs. (78)-(79) — qubit $ds^2_{QC}=\tfrac12(d\tau^2+\sin^2\tau\,d\Omega^2)$ and geodesic distance (corrected: $\cos\theta$ on the $\sin\tau_0\sin\tau_1$ term)
-- statement:
--   With $r=\sin2\tau$, $0\le\tau\le\pi/4$, the qubit metric (77) is $ds^2_{QC}=\tfrac12(d\tau^2+\sin^2\tau\,d\Omega^2)$, a cap of the 3-sphere of radius $1/\sqrt2$. The geodesic distance is
--   $$d_{QC}(\rho_0,\rho_1)=\frac{\arccos(\cos\tau_0\cos\tau_1+\sin\tau_0\sin\tau_1\cos\theta)}{\sqrt2},$$
--   $r_i=\sin2\tau_i$, $\theta$ the angle between the Bloch vectors; it is a distance (symmetric, zero only on the diagonal) and satisfies the triangle inequality.
--
--   Differences from the source:
--   - correction: d_QC(ρ₀, ρ₁) = arccos(cos τ₀ cos τ₁ cos θ + sin τ₀ sin τ₁)/√2 (Eq. (79) as printed) → arccos(cos τ₀ cos τ₁ + sin τ₀ sin τ₁ cos θ)/√2; reason: evidence: by (78) the state with (τ, n̂) is the point (cos τ, sin τ n̂) of the 3-sphere of radius 1/√2, whose great-circle distance is arccos(cos τ₀ cos τ₁ + sin τ₀ sin τ₁ cos θ)/√2; counterexample to the printed formula: τ₀ = τ₁ = 0 (both states 𝟙/2) gives θ/√2 ≠ 0; excluded cases: none
--   - reading: "By defining r ≡ sin 2τ with 0 ≤ τ ≤ π/4 we obtain … (78)" → pull-back identity gQC(sin 2τ n, 2 cos 2τ dτ n + sin 2τ w) = ½(dτ² + sin²τ‖w‖²) for 0 ≤ τ < π/4, unit n, w ⊥ n; reason: (77) is defined for r < 1; dΩ² = ‖w‖² for the velocity w of n
--   - encoding: geodesic distance of (77) → infimum over curves continuous on [0,1], C¹ on (0,1), inside the open ball on (0,1), of ∫ √gQC(γ, γ′) dt ∈ [0, ∞]; end points in the closed ball; reason: pure end points (τ = π/4) are allowed; the minimizing great-circle arc lies inside the cap
--   - reading: "a proper finite distance (satisfying the triangle inequality)" → symmetry, d = 0 iff equal Bloch vectors, triangle inequality on the closed Bloch ball; reason: the properties of a distance the paper asserts
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eqs. (78)-(79), p. 13

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic
import Definitions.hex_4e.hex_c6.Def_QChernoffMetric_Qubit

open Matrix Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eqs. (78)-(79)** (arXiv:0708.2343v2, p. 13; corrected (79)).
(i) With `r = sin 2τ`, `0 ≤ τ < π/4`, the metric (77) becomes `ds²_QC = ½(dτ² + sin²τ dΩ²)`, the
round 3-sphere of radius `1/√2`: for a unit `n`, a tangent `w ⊥ n` (`dΩ² = ‖w‖²`) and `dτ`,
`gQC(sin 2τ · n, 2 cos 2τ dτ · n + sin 2τ · w) = ½(dτ² + sin²τ ‖w‖²)`.
(ii) For qubit states `ρ₀, ρ₁` (`‖rᵢ‖ ≤ 1`, `rᵢ = sin 2τᵢ`, `τᵢ ∈ [0, π/4]`, `θ` the angle between the
Bloch vectors) the geodesic distance of (77) is
`d_QC(ρ₀, ρ₁) = arccos(cos τ₀ cos τ₁ + sin τ₀ sin τ₁ cos θ)/√2`
(printed: `arccos(cos τ₀ cos τ₁ cos θ + sin τ₀ sin τ₁)/√2`).
(iii) `d_QC` is a distance on the Bloch ball: symmetric, zero exactly on the diagonal, and it
satisfies the triangle inequality. -/
theorem eq_78_79 :
    (∀ τ : ℝ, τ ∈ Set.Ico 0 (Real.pi / 4) → ∀ n w : Vec3, nrm3 n = 1 → dot3 n w = 0 → ∀ dτ : ℝ,
      gQC (Real.sin (2 * τ) • n) ((2 * Real.cos (2 * τ) * dτ) • n + Real.sin (2 * τ) • w) =
        (1 / 2 : ℝ) * (dτ ^ 2 + Real.sin τ ^ 2 * dot3 w w)) ∧
    (∀ r₀ r₁ : Vec3, nrm3 r₀ ≤ 1 → nrm3 r₁ ≤ 1 → ∀ c : ℝ,
      (r₀ ≠ 0 → r₁ ≠ 0 → c = dot3 r₀ r₁ / (nrm3 r₀ * nrm3 r₁)) →
        let τ₀ := Real.arcsin (nrm3 r₀) / 2
        let τ₁ := Real.arcsin (nrm3 r₁) / 2
        qcGeodesicDist r₀ r₁ = ENNReal.ofReal
          (Real.arccos (Real.cos τ₀ * Real.cos τ₁ + Real.sin τ₀ * Real.sin τ₁ * c) / Real.sqrt 2)) ∧
    (∀ r₀ r₁ r₂ : Vec3, nrm3 r₀ ≤ 1 → nrm3 r₁ ≤ 1 → nrm3 r₂ ≤ 1 →
      qcGeodesicDist r₀ r₁ = qcGeodesicDist r₁ r₀ ∧
        (qcGeodesicDist r₀ r₁ = 0 ↔ r₀ = r₁) ∧
        qcGeodesicDist r₀ r₂ ≤ qcGeodesicDist r₀ r₁ + qcGeodesicDist r₁ r₂) := by sorry

end QChernoffMetric
