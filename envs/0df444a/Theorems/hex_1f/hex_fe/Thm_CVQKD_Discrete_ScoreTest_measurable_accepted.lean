-- Prove2me | Theorems.hex_1f.hex_fe.Thm_CVQKD_Discrete_ScoreTest_measurable_accepted
-- name    : CVQKD.Discrete.ScoreTest.measurable_accepted
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:33.969096+00:00
-- url     : https://prove2.me/theorems/1ffecaa0-b943-5237-b839-c58b4d857103
-- title:
--   measurable accepted (Discrete.Recovery.Profile)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Profile` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.ScoreTest.measurable_accepted`) establishes the formalized property **measurable accepted** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Charges and acceptance are evaluated on the original samples. The additional measurable test can include, for example, energy constraints.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.ScoreTest.measurable_accepted` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.ScoreTest.measurable_accepted (r : Fin n → Fin m) : MeasurableSet (T.accepted r)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Profile.lean#L53-L69

import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Charges and acceptance are evaluated on the original samples. The
additional measurable test can include, for example, energy constraints. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m l : ℕ}
open CVQKD.Discrete.ScoreTest
variable (T : ScoreTest n m l)

theorem CVQKD.Discrete.ScoreTest.measurable_accepted (r : Fin n → Fin m) : MeasurableSet (T.accepted r) := by sorry
