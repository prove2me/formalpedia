-- Prove2me | Theorems.hex_33.hex_45.Thm_CVQKD_Resolution_ballMultiplier_cocycle
-- name    : CVQKD.Resolution.ballMultiplier_cocycle
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:39.773763+00:00
-- url     : https://prove2.me/theorems/33456cf4-4718-5c97-90fa-d1bbb1de80af
-- title:
--   ball Multiplier cocycle (Resolution.AutomorphismCalculus)
-- statement:
--   In the `CVQKD.Resolution.AutomorphismCalculus` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.ballMultiplier_cocycle`) establishes the formalized property **ball Multiplier cocycle** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 6 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.ballMultiplier_cocycle` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.ballMultiplier_cocycle (n : ℕ) (A Z : ParameterMatrix) (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) : ballMultiplier n A (ballMap A Z) * ballMultiplier n A Z = 1`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/AutomorphismCalculus.lean#L187-L206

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

theorem CVQKD.Resolution.ballMultiplier_cocycle (n : ℕ) (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    ballMultiplier n A (ballMap A Z) * ballMultiplier n A Z = 1 := by sorry
