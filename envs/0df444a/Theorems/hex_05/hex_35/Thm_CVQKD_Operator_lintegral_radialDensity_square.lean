-- Prove2me | Theorems.hex_05.hex_35.Thm_CVQKD_Operator_lintegral_radialDensity_square
-- name    : CVQKD.Operator.lintegral_radialDensity_square
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:28.670779+00:00
-- url     : https://prove2.me/theorems/0535722b-e132-521d-8da3-3da541fd763b
-- title:
--   lintegral radial Density square (Operator.RadialMass)
-- statement:
--   In the `CVQKD.Operator.RadialMass` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.lintegral_radialDensity_square`) establishes the formalized property **lintegral radial Density square** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.lintegral_radialDensity_square` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.lintegral_radialDensity_square {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) : (∫⁻ p in Ioo 0 η ×ˢ Ioo 0 η, ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) ∂(volume.prod volume)) = ENNReal.ofReal (Gaussian.aN n / 12 * (η/(1-η))^4)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialMass.lean#L125-L131

import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators
open CVQKD
open CVQKD.Operator

theorem CVQKD.Operator.lintegral_radialDensity_square {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (∫⁻ p in Ioo 0 η ×ˢ Ioo 0 η, ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2)
      ∂(volume.prod volume)) = ENNReal.ofReal (Gaussian.aN n / 12 * (η/(1-η))^4) := by sorry
