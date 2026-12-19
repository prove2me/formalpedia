-- Prove2me | Theorems.hex_3c.hex_f1.Thm_CVQKD_Operator_integral_omitted_normalizedSector_norm_sq
-- name    : CVQKD.Operator.integral_omitted_normalizedSector_norm_sq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:23.702009+00:00
-- url     : https://prove2.me/theorems/3cf1d41d-07bc-55ba-a123-b3b470a03e29
-- title:
--   integral omitted normalized Sector norm sq (Operator.RadialPushforward)
-- statement:
--   In the `CVQKD.Operator.RadialPushforward` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.integral_omitted_normalizedSector_norm_sq`) establishes the formalized property **integral omitted normalized Sector norm sq** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 11 definition bundles and 8 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.integral_omitted_normalizedSector_norm_sq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.integral_omitted_normalizedSector_norm_sq {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) : (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖^2 ∂manuscriptMeasure n) = Gaussian.radialOmittedIntegral n k η`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialPushforward.lean#L294-L302

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.integral_omitted_normalizedSector_norm_sq {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖^2 ∂manuscriptMeasure n) =
      Gaussian.radialOmittedIntegral n k η := by sorry
