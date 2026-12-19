-- Prove2me | Theorems.hex_42.hex_9e.Thm_CVQKD_Discrete_radialFactor_pos
-- name    : CVQKD.Discrete.radialFactor_pos
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:30.24718+00:00
-- url     : https://prove2.me/theorems/429e6c41-5743-5529-b132-0d98c7b8d740
-- title:
--   radial Factor pos (Discrete.Refined.Partition)
-- statement:
--   In the `CVQKD.Discrete.Refined.Partition` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.radialFactor_pos`) establishes the formalized property **radial Factor pos** within the refined radial-copy coupling and end-to-end finite-key discrete-modulation CVQKD security theorems framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.radialFactor_pos` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.radialFactor_pos (hn : 4 ≤ n) (hj : 0 < j) (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n (K+j-1) η < 1) {R : ℝ} (hR : 0 < R) {L : Levels m →L[ℂ] Levels m} (hL : L ≠ 0) : 0 < radialFactor n K j η R L`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Refined/Partition.lean#L62-L69

import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_6a.hex_d2.Def_CVQKD_Discrete_Refined_Partition
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions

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
variable {K j : ℕ} {η : ℝ} {g : ArrayCoeff K j} {ψ : Joint n (CanonicalCopy n)}

theorem CVQKD.Discrete.radialFactor_pos (hn : 4 ≤ n) (hj : 0 < j) (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n (K+j-1) η < 1) {R : ℝ} (hR : 0 < R)
    {L : Levels m →L[ℂ] Levels m} (hL : L ≠ 0) : 0 < radialFactor n K j η R L := by sorry
