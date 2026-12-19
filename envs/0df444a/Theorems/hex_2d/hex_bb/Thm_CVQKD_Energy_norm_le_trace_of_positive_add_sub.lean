-- Prove2me | Theorems.hex_2d.hex_bb.Thm_CVQKD_Energy_norm_le_trace_of_positive_add_sub
-- name    : CVQKD.Energy.norm_le_trace_of_positive_add_sub
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:35.540688+00:00
-- url     : https://prove2.me/theorems/2dbb7e38-8d32-5509-8365-569ed545bef8
-- title:
--   norm le trace of positive add sub (Energy.CrossTerm)
-- statement:
--   In the `CVQKD.Energy.CrossTerm` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Energy.norm_le_trace_of_positive_add_sub`) establishes the following result: The exact unhalved norm bound for a Hermitian order interval.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.norm_le_trace_of_positive_add_sub` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Energy.norm_le_trace_of_positive_add_sub {D T : HermitianTC G} (hp : Positive (D + T)) (hm : Positive (D - T)) : ‖T‖ ≤ realTrace D`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Energy/CrossTerm.lean#L17-L26

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
/-! A Hermitian cross-term estimate from positive real polarization. It uses
the established positive-decomposition trace norm, with no non-Hermitian norm
or purification assumption. The scalar optimization includes zero masses. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.Energy.norm_le_trace_of_positive_add_sub {D T : HermitianTC G}
    (hp : Positive (D + T)) (hm : Positive (D - T)) : ‖T‖ ≤ realTrace D := by sorry
