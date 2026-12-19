-- Prove2me | Theorems.hex_14.hex_94.Thm_CVQKD_Discrete_capped_distance
-- name    : CVQKD.Discrete.capped_distance
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:27:21.193213+00:00
-- url     : https://prove2.me/theorems/14944ebf-7584-5012-acbb-6679a1cc495e
-- title:
--   capped distance (Discrete.Projection.Cap)
-- statement:
--   In the `CVQKD.Discrete.Projection.Cap` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.capped_distance`) establishes the formalized property **capped distance** within the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 5 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.capped_distance` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.capped_distance (hx : Integrable x μ) (hy : Integrable y μ) (hd : Integrable d μ) (h : ∀ z, Compatible (x z) (y z) (d z)) {δ : ℝ} (he : totalTrace μ d ≤ δ) : (∫ z, ‖capped μ x z - capped μ y z‖ ∂μ) ≤ 2 * Real.sqrt δ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Cap.lean#L67-L104

import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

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
open CVQKD.Energy
variable {x y d : X → HermitianTC H}

theorem CVQKD.Discrete.capped_distance (hx : Integrable x μ) (hy : Integrable y μ) (hd : Integrable d μ)
    (h : ∀ z, Compatible (x z) (y z) (d z))
    {δ : ℝ} (he : totalTrace μ d ≤ δ) :
    (∫ z, ‖capped μ x z - capped μ y z‖ ∂μ) ≤ 2 * Real.sqrt δ := by sorry
