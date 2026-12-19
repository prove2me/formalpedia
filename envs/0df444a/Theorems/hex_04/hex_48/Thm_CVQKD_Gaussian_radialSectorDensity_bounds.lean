-- Prove2me | Theorems.hex_04.hex_48.Thm_CVQKD_Gaussian_radialSectorDensity_bounds
-- name    : CVQKD.Gaussian.radialSectorDensity_bounds
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:59.648966+00:00
-- url     : https://prove2.me/theorems/044808df-c722-5545-b058-651ca037371d
-- title:
--   radial Sector Density bounds (Gaussian.RadialTail)
-- statement:
--   In the `CVQKD.Gaussian.RadialTail` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.radialSectorDensity_bounds`) establishes the formalized property **radial Sector Density bounds** within the Gaussian de Finetti scalar tail bounds, regularized beta integrals, and coherent-state mixtures framework.
--
--   Module context: # The p=q=2 scalar radial-tail theorem The integrand is the literal degree probability times the radial density in Section 3 of the manuscript. Integrability, singular endpoint cancellation, finite-sum integration, the union bound and exact beta normalization are proved. The result includes the literal half-open omitted domain and the exact original prefactor. No coherent-state resolution or operator theorem is assumed here.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.radialSectorDensity_bounds` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.radialSectorDensity_bounds {n : ℕ} (hn : 4 ≤ n) (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ unitSquare) : 0 ≤ radialSectorDensity n k z ∧ radialSectorDensity n k z ≤ radialMajorant n k z`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/RadialTail.lean#L98-L106

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope

noncomputable section
/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/
open MeasureTheory Set Filter
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.radialSectorDensity_bounds {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    0 ≤ radialSectorDensity n k z ∧ radialSectorDensity n k z ≤ radialMajorant n k z := by sorry
