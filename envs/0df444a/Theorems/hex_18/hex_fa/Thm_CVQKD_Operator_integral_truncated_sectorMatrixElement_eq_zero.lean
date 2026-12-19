-- Prove2me | Theorems.hex_18.hex_fa.Thm_CVQKD_Operator_integral_truncated_sectorMatrixElement_eq_zero
-- name    : CVQKD.Operator.integral_truncated_sectorMatrixElement_eq_zero
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:12.219564+00:00
-- url     : https://prove2.me/theorems/18fa540f-798d-5a4b-a32a-fd74ad8fa63b
-- title:
--   integral truncated sector Matrix Element eq zero (Operator.Phase)
-- statement:
--   In the `CVQKD.Operator.Phase` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.integral_truncated_sectorMatrixElement_eq_zero`) establishes the following result: Cancellation is for the restricted parameter measure, and the test vectors may be arbitrary ambient Hilbert-space vectors.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 8 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.integral_truncated_sectorMatrixElement_eq_zero` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.integral_truncated_sectorMatrixElement_eq_zero (n k l : ℕ) (η : ℝ) (hkl : k ≠ l) (u v : PhysicalSpace n) : (∫ A, sectorMatrixElement n k l u v A ∂truncatedMeasure n η) = 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Phase.lean#L70-L91

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.integral_truncated_sectorMatrixElement_eq_zero (n k l : ℕ) (η : ℝ)
    (hkl : k ≠ l) (u v : PhysicalSpace n) :
    (∫ A, sectorMatrixElement n k l u v A ∂truncatedMeasure n η) = 0 := by sorry
