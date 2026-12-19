-- Prove2me | Theorems.hex_31.hex_49.Thm_CVQKD_Discrete_contracted_mixture
-- name    : CVQKD.Discrete.contracted_mixture
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:36.792005+00:00
-- url     : https://prove2.me/theorems/3149d4b5-58c8-543a-9624-341de051eb69
-- title:
--   contracted mixture (Discrete.Contracted.Mixture)
-- statement:
--   In the `CVQKD.Discrete.Contracted.Mixture` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.contracted_mixture`) establishes the formalized property **contracted mixture** within the radial-copy contraction operators, radial budgets, and contracted trace-distance bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 15, importing 22 definition bundles and 12 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.contracted_mixture` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.contracted_mixture (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n) {G : Set ParameterMatrix} (hg : MeasurableSet G) {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η)) {c : ℝ} (hc : (∫ Λ, ‖b Λ‖^2 ∂normalizedMeasure n η) ≤ c) {R : ℝ} (hR : 0 < R) : let μ := normalizedMeasure n η let f := fun z => D.emit (assembled T L U μ b (G.indicator (contractWave...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Contracted/Mixture.lean#L46-L86

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable [SeparableSpace E]
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (D : Instrument (CanonicalCopy n) J E)
  (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
  (hmB : AEStronglyMeasurable B (normalizedMeasure n η)) (hB : ∀ Λ, ‖B Λ‖ ≤ 1)
include hn h0 h1 hmB hB

theorem CVQKD.Discrete.contracted_mixture (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : J → ModeUnitary n) {G : Set ParameterMatrix} (hg : MeasurableSet G)
    {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η)) {c : ℝ}
    (hc : (∫ Λ, ‖b Λ‖^2 ∂normalizedMeasure n η) ≤ c) {R : ℝ} (hR : 0 < R) :
    let μ := normalizedMeasure n η
    let f := fun z => D.emit (assembled T L U μ b (G.indicator (contractWave B (filteredWave n R))) z)
    ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤ (c * filterConstant n L R) •
      operator (gaussianEveReference n bobVariance (contractedState D B) μ y) := by sorry
