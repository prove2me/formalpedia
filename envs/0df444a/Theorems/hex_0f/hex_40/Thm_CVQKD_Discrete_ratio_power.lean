-- Prove2me | Theorems.hex_0f.hex_40.Thm_CVQKD_Discrete_ratio_power
-- name    : CVQKD.Discrete.ratio_power
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:06.635653+00:00
-- url     : https://prove2.me/theorems/0f40edaf-035d-598b-90ac-f44e317e22be
-- title:
--   ratio power (Discrete.Protocol.SpectralRatio)
-- statement:
--   In the `CVQKD.Discrete.Protocol.SpectralRatio` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.ratio_power`) establishes the formalized property **ratio power** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Regularised joint filter. A variational order proof in arbitrary Hilbert spaces, without diagonalising either marginal.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.ratio_power` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.ratio_power {s t x : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 2) : (t / (s+t))^2 ≤ (t/s)^x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/SpectralRatio.lean#L25-L33

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter

noncomputable section
/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
open CVQKD
open CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal
open MeasureTheory Filter
open scoped Topology
open CVQKD.Heterodyne
open scoped ENNReal

theorem CVQKD.Discrete.ratio_power {s t x : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (t / (s+t))^2 ≤ (t/s)^x := by sorry
