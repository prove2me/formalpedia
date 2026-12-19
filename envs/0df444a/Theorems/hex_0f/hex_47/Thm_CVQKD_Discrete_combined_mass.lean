-- Prove2me | Theorems.hex_0f.hex_47.Thm_CVQKD_Discrete_combined_mass
-- name    : CVQKD.Discrete.combined_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:04.399383+00:00
-- url     : https://prove2.me/theorems/0f477604-1e02-5604-8ff8-5def3bedcc17
-- title:
--   combined mass (Discrete.Assembly.Record)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Record` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.combined_mass`) establishes the formalized property **combined mass** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.combined_mass` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.combined_mass [IsProbabilityMeasure μ] {a b : Sample n m → J → H} (ha : ∀ j, AEStronglyMeasurable (fun z => a z j) (sampleMeasure n m)) (hb : ∀ j, AEStronglyMeasurable (fun z => b z j) (sampleMeasure n m)) (W : J → H →L[ℂ] H) (p : J → Words n m → X → ℝ≥0∞) {c t : ℝ} (hc : 0 ≤ c) (hx : ∀ j r, (∫⁻ y : Outcome n, mass (W j (a (y,r) j - b (y,r) j))) ≤ ENNReal.ofReal c * ∫⁻ x, p j r x ∂μ) (hp : ∀...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Record.lean#L60-L87

import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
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
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
omit [CompleteSpace H]

theorem CVQKD.Discrete.combined_mass [IsProbabilityMeasure μ] {a b : Sample n m → J → H}
    (ha : ∀ j, AEStronglyMeasurable (fun z => a z j) (sampleMeasure n m))
    (hb : ∀ j, AEStronglyMeasurable (fun z => b z j) (sampleMeasure n m))
    (W : J → H →L[ℂ] H) (p : J → Words n m → X → ℝ≥0∞)
    {c t : ℝ} (hc : 0 ≤ c)
    (hx : ∀ j r, (∫⁻ y : Outcome n, mass (W j (a (y,r) j - b (y,r) j))) ≤
        ENNReal.ofReal c * ∫⁻ x, p j r x ∂μ)
    (hp : ∀ᵐ x ∂μ, ∑ j, ∑ r, p j r x ≤ ENNReal.ofReal (Real.pi^n * t)) :
    (∫⁻ z, ∑ j, mass (W j (a z j - b z j)) ∂sampleMeasure n m) ≤ ENNReal.ofReal (c*t) := by sorry
