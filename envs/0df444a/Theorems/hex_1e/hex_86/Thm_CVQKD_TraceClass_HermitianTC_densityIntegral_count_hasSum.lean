-- Prove2me | Theorems.hex_1e.hex_86.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_count_hasSum
-- name    : CVQKD.TraceClass.HermitianTC.densityIntegral_count_hasSum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:01.739993+00:00
-- url     : https://prove2.me/theorems/1e862baf-815a-5138-9b77-4b9cd65e0099
-- title:
--   density Integral count has Sum (TraceClass.PositiveSeries)
-- statement:
--   In the `CVQKD.TraceClass.PositiveSeries` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.densityIntegral_count_hasSum`) establishes the formalized property **density Integral count has Sum** within the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges framework.
--
--   Module context: Positive series converge in the genuine trace norm when their ambient operator sum and scalar trace sum agree. Completeness of the trace-class subtype is neither assumed nor used.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.densityIntegral_count_hasSum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.densityIntegral_count_hasSum [SeparableSpace H] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] {f : I → HermitianTC H} (hi : Integrable f Measure.count) (hp : ∀ i, Positive (f i)) : HasSum f (densityIntegral f Measure.count)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/PositiveSeries.lean#L43-L54

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
/-! Positive series converge in the genuine trace norm when their ambient
operator sum and scalar trace sum agree. Completeness of the trace-class
subtype is neither assumed nor used. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.TraceClass.HermitianTC.densityIntegral_count_hasSum [SeparableSpace H]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {f : I → HermitianTC H} (hi : Integrable f Measure.count) (hp : ∀ i, Positive (f i)) :
    HasSum f (densityIntegral f Measure.count) := by sorry
