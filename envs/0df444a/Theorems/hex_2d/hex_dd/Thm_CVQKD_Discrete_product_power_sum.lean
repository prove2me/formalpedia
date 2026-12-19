-- Prove2me | Theorems.hex_2d.hex_dd.Thm_CVQKD_Discrete_product_power_sum
-- name    : CVQKD.Discrete.product_power_sum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:28.147484+00:00
-- url     : https://prove2.me/theorems/2ddd9cfc-32e6-5d09-bf5c-075ecb54b74c
-- title:
--   product power sum (Discrete.Moment.Thermal)
-- statement:
--   In the `CVQKD.Discrete.Moment.Thermal` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.product_power_sum`) establishes the formalized property **product power sum** within the moment-matrix rows, thermal majorants, spectral weights, and marginal moment formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.product_power_sum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.product_power_sum (n : ℕ) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) {z c : ℝ} (hc : HasSum (fun i => p i ^ z) c) : HasSum (fun k : Fin n → I => (∏ i, p (k i)) ^ z) (c ^ n)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Moment/Thermal.lean#L40-L53

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.Discrete.product_power_sum (n : ℕ) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {z c : ℝ} (hc : HasSum (fun i => p i ^ z) c) :
    HasSum (fun k : Fin n → I => (∏ i, p (k i)) ^ z) (c ^ n) := by sorry
