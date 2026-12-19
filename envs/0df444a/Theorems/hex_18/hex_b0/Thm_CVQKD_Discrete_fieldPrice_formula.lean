-- Prove2me | Theorems.hex_18.hex_b0.Thm_CVQKD_Discrete_fieldPrice_formula
-- name    : CVQKD.Discrete.fieldPrice_formula
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:04.132496+00:00
-- url     : https://prove2.me/theorems/18b0326a-4db4-57b6-9bb0-e7e5a2ae3f00
-- title:
--   field Price formula (Discrete.Recovery.RecordKets)
-- statement:
--   In the `CVQKD.Discrete.Recovery.RecordKets` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.fieldPrice_formula`) establishes the following result: The factor 1/π per Alice outcome is in fieldPrice. The remaining n factors of 1/π for Bob are inserted at the outer integration.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.fieldPrice_formula` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.fieldPrice_formula (s h a : ℝ) (x y : Outcome n) : fieldPrice s h a (WithLp.ofLp y) (WithLp.ofLp x) = piWeight ^ n * ENNReal.ofReal (Real.exp (-s * (h * ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * a * (inner ℂ x y).re)))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/RecordKets.lean#L70-L83

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m : ℕ}

theorem CVQKD.Discrete.fieldPrice_formula (s h a : ℝ) (x y : Outcome n) :
    fieldPrice s h a (WithLp.ofLp y) (WithLp.ofLp x) =
      piWeight ^ n * ENNReal.ofReal (Real.exp (-s *
        (h * ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * a * (inner ℂ x y).re))) := by sorry
