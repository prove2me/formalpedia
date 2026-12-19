-- Prove2me | Theorems.hex_45.hex_45.Thm_CVQKD_Parallel_Reconciliation_densityIntegral_fubini
-- name    : CVQKD.Parallel.Reconciliation.densityIntegral_fubini
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:17.315534+00:00
-- url     : https://prove2.me/theorems/45450af1-8b8b-5e0d-8102-5a1ec8f6f9f0
-- title:
--   density Integral fubini (Parallel.Reconciliation.PrehashIntegral)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashIntegral` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Reconciliation.densityIntegral_fubini`) establishes the following result: Fubini for positive densities valued in the existing arbitrary-Eve trace class. All interchanges are proved in the complete ambient operator space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.densityIntegral_fubini` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Reconciliation.densityIntegral_fubini [SFinite μ] [SFinite ν] {f : X × Y → HermitianTC E} (hf : Integrable f (μ.prod ν)) (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) : densityIntegral (fun x => densityIntegral (fun y => f (x,y)) ν) μ = densityIntegral f (μ.prod ν)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/PrehashIntegral.lean#L106-L126

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! Actual positive trace-class integration for the reconciliation interface.
The norm is the existing Hermitian trace norm. No completeness of the
infinite-dimensional trace-class type and no finite Eve dimension are assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.Parallel.Reconciliation.densityIntegral_fubini [SFinite μ] [SFinite ν]
    {f : X × Y → HermitianTC E} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    densityIntegral (fun x => densityIntegral (fun y => f (x,y)) ν) μ =
      densityIntegral f (μ.prod ν) := by sorry
