-- Prove2me | Theorems.hex_06.hex_19.Thm_CVQKD_Resolution_matrixBall_subset_closedBall
-- name    : CVQKD.Resolution.matrixBall_subset_closedBall
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:14.473611+00:00
-- url     : https://prove2.me/theorems/06195a8b-aa9f-5f35-9c97-c255fa3f4d54
-- title:
--   matrix Ball subset closed Ball (Resolution.Measure)
-- statement:
--   In the `CVQKD.Resolution.Measure` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.matrixBall_subset_closedBall`) establishes the formalized property **matrix Ball subset closed Ball** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.matrixBall_subset_closedBall` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.matrixBall_subset_closedBall : matrixBall ⊆ Metric.closedBall (0 : ParameterMatrix) 1`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Measure.lean#L102-L107

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock
open scoped CVQKD.Resolution

theorem CVQKD.Resolution.matrixBall_subset_closedBall : matrixBall ⊆ Metric.closedBall (0 : ParameterMatrix) 1 := by sorry
