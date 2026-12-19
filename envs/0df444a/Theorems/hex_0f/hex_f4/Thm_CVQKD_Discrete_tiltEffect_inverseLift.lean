-- Prove2me | Theorems.hex_0f.hex_f4.Thm_CVQKD_Discrete_tiltEffect_inverseLift
-- name    : CVQKD.Discrete.tiltEffect_inverseLift
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:24.250125+00:00
-- url     : https://prove2.me/theorems/0ff439ab-88ec-5e5a-a45a-7eea24792df8
-- title:
--   tilt Effect inverse Lift (Discrete.InverseCompression)
-- statement:
--   In the `CVQKD.Discrete.InverseCompression` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.tiltEffect_inverseLift`) establishes the formalized property **tilt Effect inverse Lift** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Exact compression of the full inverse to an arbitrary number cutoff. The inverse is only specified on the range of the number embedding.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.tiltEffect_inverseLift` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.tiltEffect_inverseLift (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) : (tiltEffect d w g).comp (inverseLift m d w g) = numberEmbed m`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/InverseCompression.lean#L60-L64

import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Exact compression of the full inverse to an arbitrary number cutoff.
The inverse is only specified on the range of the number embedding. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap

theorem CVQKD.Discrete.tiltEffect_inverseLift (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (tiltEffect d w g).comp (inverseLift m d w g) = numberEmbed m := by sorry
