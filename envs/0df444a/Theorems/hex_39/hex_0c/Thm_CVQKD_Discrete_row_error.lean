-- Prove2me | Theorems.hex_39.hex_0c.Thm_CVQKD_Discrete_row_error
-- name    : CVQKD.Discrete.row_error
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:04.610809+00:00
-- url     : https://prove2.me/theorems/390c5058-5686-5bdf-88f7-a686a66068e0
-- title:
--   row error (Discrete.Assembly.Record)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Record` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.row_error`) establishes the formalized property **row error** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 12 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.row_error` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.row_error [IsFiniteMeasure μ] {b : X → ℂ} {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G) {c : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) (W : CanonicalCopy n →L[ℂ] CanonicalCopy n) (j : J) (r : Words n m) : (∫⁻ y : Outcome n, mass (W (assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j))) ≤ ENNReal.ofReal c * ∫⁻ x, ∫⁻ y, mass (W (testedRow T L (U j) (f...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Record.lean#L21-L48

import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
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
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
omit [Fintype J]

theorem CVQKD.Discrete.row_error [IsFiniteMeasure μ] {b : X → ℂ}
    {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G)
    {c : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) (W : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (j : J) (r : Words n m) :
    (∫⁻ y : Outcome n, mass (W (assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j))) ≤
      ENNReal.ofReal c * ∫⁻ x, ∫⁻ y, mass (W
        (testedRow T L (U j) (fun x => F x - G x) r y x)) ∂volume ∂μ := by sorry
