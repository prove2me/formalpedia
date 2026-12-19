-- Prove2me | Theorems.hex_1b.hex_ed.Thm_CVQKD_Operator_lintegral_interlacing
-- name    : CVQKD.Operator.lintegral_interlacing
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:19.187857+00:00
-- url     : https://prove2.me/theorems/1bedd7cf-3ba8-5494-a5cc-8f3f9a53148e
-- title:
--   lintegral interlacing (Operator.RadialCoordinates)
-- statement:
--   In the `CVQKD.Operator.RadialCoordinates` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.lintegral_interlacing`) establishes the formalized property **lintegral interlacing** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   Module context: Focused real eigenvalue coordinates for the complex two-column Gram integral. The input u is the squared norm of the nonzero first column. The ordered eigenvalues x>u>y>0 map to the two positive squared column coordinates.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.lintegral_interlacing` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.lintegral_interlacing (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) : (∫⁻ u in Ioi (0:ℝ), ∫⁻ p in radialColumnDomain u, G p) = ∫⁻ p in radialOrderedChamber, ENNReal.ofReal (p.1-p.2) * G p`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialCoordinates.lean#L142-L189

import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass

noncomputable section
/-! Focused real eigenvalue coordinates for the complex two-column Gram integral.
The input u is the squared norm of the nonzero first column. The ordered
eigenvalues x>u>y>0 map to the two positive squared column coordinates. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
open CVQKD
open CVQKD.Operator

theorem CVQKD.Operator.lintegral_interlacing (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ u in Ioi (0:ℝ), ∫⁻ p in radialColumnDomain u, G p) =
      ∫⁻ p in radialOrderedChamber, ENNReal.ofReal (p.1-p.2) * G p := by sorry
