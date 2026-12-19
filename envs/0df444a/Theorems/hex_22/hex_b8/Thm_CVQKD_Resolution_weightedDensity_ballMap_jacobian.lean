-- Prove2me | Theorems.hex_22.hex_b8.Thm_CVQKD_Resolution_weightedDensity_ballMap_jacobian
-- name    : CVQKD.Resolution.weightedDensity_ballMap_jacobian
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:38.920506+00:00
-- url     : https://prove2.me/theorems/22b85ae1-d6bc-540b-9868-3df8fb1bd1d8
-- title:
--   weighted Density ball Map jacobian (Resolution.AutomorphismCalculus)
-- statement:
--   In the `CVQKD.Resolution.AutomorphismCalculus` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.weightedDensity_ballMap_jacobian`) establishes the formalized property **weighted Density ball Map jacobian** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 6 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.weightedDensity_ballMap_jacobian` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.weightedDensity_ballMap_jacobian (n : ℕ) (hn : 4 ≤ n) (A Z : ParameterMatrix) (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) : weightedDensity n (ballMap A Z) * |((ballMapDeriv A Z).restrictScalars ℝ).det| = weightedDensity n Z * ‖ballMultiplier n A Z‖ ^ 2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/AutomorphismCalculus.lean#L154-L171

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.weightedDensity_ballMap_jacobian (n : ℕ) (hn : 4 ≤ n)
    (A Z : ParameterMatrix) (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    weightedDensity n (ballMap A Z) * |((ballMapDeriv A Z).restrictScalars ℝ).det| =
      weightedDensity n Z * ‖ballMultiplier n A Z‖ ^ 2 := by sorry
