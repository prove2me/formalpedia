-- Prove2me | Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability
-- name    : CVQKD.VirtualSymmetry.normalizedMeasure_probability
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:12.43183+00:00
-- url     : https://prove2.me/theorems/1c4c69e0-f938-578d-bed1-f34f772260d7
-- title:
--   normalized Measure probability (VirtualSymmetry.CanonicalComparisonBase)
-- statement:
--   In the `CVQKD.VirtualSymmetry.CanonicalComparisonBase` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.VirtualSymmetry.normalizedMeasure_probability`) establishes the formalized property **normalized Measure probability** within the virtual Gaussian symmetrization and passive symplectic/unitary invariance framework.
--
--   Module context: Full coherent-mixture and retained-measurement interfaces used by the canonical Gaussian comparison. The coherent family is never projected.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 7 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.normalizedMeasure_probability` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.VirtualSymmetry.normalizedMeasure_probability (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : IsProbabilityMeasure (normalizedMeasure n η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/CanonicalComparisonBase.lean#L67-L69

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
/-! Full coherent-mixture and retained-measurement interfaces used by the
canonical Gaussian comparison. The coherent family is never projected. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

theorem CVQKD.VirtualSymmetry.normalizedMeasure_probability (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) : IsProbabilityMeasure (normalizedMeasure n η) := by sorry
