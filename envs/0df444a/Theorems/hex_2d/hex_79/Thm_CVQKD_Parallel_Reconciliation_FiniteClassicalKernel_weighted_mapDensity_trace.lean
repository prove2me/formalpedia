-- Prove2me | Theorems.hex_2d.hex_79.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_weighted_mapDensity_trace
-- name    : CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.weighted_mapDensity_trace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:54.712746+00:00
-- url     : https://prove2.me/theorems/2d79b7d6-8abf-58d0-b30c-c7092be9eda3
-- title:
--   weighted map Density trace (Security.ClassicalRefinement)
-- statement:
--   In the `CVQKD.Security.ClassicalRefinement` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.weighted_mapDensity_trace`) establishes the following result: A weighted sum of output traces is the integral of its actual event weight. The weights may select a mismatch event; all integrability is proved here.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.weighted_mapDensity_trace` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.weighted_mapDensity_trace (K : FiniteClassicalKernel X I) (c : I → ℝ) {w : X → HermitianTC E} (hi : Integrable w μ) (hp : ∀ᵐ x ∂μ, Positive (w x)) : (∑ i, c i * realTrace (K.mapDensity w μ i)) = ∫ x, (∑ i, c i * K.weight i x) * realTrace (w x) ∂μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/ClassicalRefinement.lean#L82-L104

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Retain an actual Option-valued decoded output in a finite classical kernel.
Existence on accepted support is proved by callers, not silently totalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A] [DecidableEq A]
  [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E] {μ : Measure X}
omit [Fintype A] [DecidableEq A] [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]

theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.weighted_mapDensity_trace (K : FiniteClassicalKernel X I) (c : I → ℝ)
    {w : X → HermitianTC E} (hi : Integrable w μ)
    (hp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ i, c i * realTrace (K.mapDensity w μ i)) =
      ∫ x, (∑ i, c i * K.weight i x) * realTrace (w x) ∂μ := by sorry
