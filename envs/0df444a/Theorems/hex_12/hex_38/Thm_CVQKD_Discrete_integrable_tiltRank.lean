-- Prove2me | Theorems.hex_12.hex_38.Thm_CVQKD_Discrete_integrable_tiltRank
-- name    : CVQKD.Discrete.integrable_tiltRank
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:18.905832+00:00
-- url     : https://prove2.me/theorems/12380ce4-b24b-5d45-b0e2-992bae00fee2
-- title:
--   integrable tilt Rank (Discrete.TiltedEffect)
-- statement:
--   In the `CVQKD.Discrete.TiltedEffect` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.integrable_tiltRank`) establishes the formalized property **integrable tilt Rank** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: The continuous heterodyne integral and its action on the full one-mode space. The weight includes the heterodyne factor 1/π.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.integrable_tiltRank` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.integrable_tiltRank {d : ℝ} (hd : 1 < d) (w : ℂ) (g : ℝ) : Integrable (fun x => rankOne ℂ (tiltKet d w g x) (tiltKet d w g x))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/TiltedEffect.lean#L38-L47

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

noncomputable section
/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.integrable_tiltRank {d : ℝ} (hd : 1 < d) (w : ℂ) (g : ℝ) :
    Integrable (fun x => rankOne ℂ (tiltKet d w g x) (tiltKet d w g x)) := by sorry
