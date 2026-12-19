-- Prove2me | Theorems.hex_17.hex_94.Thm_CVQKD_Discrete_Compatible_polar
-- name    : CVQKD.Discrete.Compatible.polar
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:59.041097+00:00
-- url     : https://prove2.me/theorems/17945e9e-deb2-5fc4-bce9-f585180caec2
-- title:
--   polar (Discrete.Projection.Polar)
-- statement:
--   In the `CVQKD.Discrete.Projection.Polar` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Compatible.polar`) establishes the formalized property **polar** within the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Compatible.polar` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Compatible.polar (h : Compatible x y d) (a b : ℝ) {t : ℝ} (ht : 0 < t) : 2 * ‖a^2 • x - b^2 • y‖ ≤ t * (2 * (a^2 * realTrace x + b^2 * realTrace y)) + t⁻¹ * realTrace (pairForm x y d a b)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Polar.lean#L35-L65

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
variable {x y d : HermitianTC H}

theorem CVQKD.Discrete.Compatible.polar (h : Compatible x y d) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * ‖a^2 • x - b^2 • y‖ ≤
      t * (2 * (a^2 * realTrace x + b^2 * realTrace y)) +
        t⁻¹ * realTrace (pairForm x y d a b) := by sorry
