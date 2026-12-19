-- Prove2me | Theorems.hex_2d.hex_4f.Thm_CVQKD_Discrete_dampedRaise_intertwines
-- name    : CVQKD.Discrete.dampedRaise_intertwines
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:43:11.081413+00:00
-- url     : https://prove2.me/theorems/2d4f7f2c-649e-5274-9ea0-4e7892e9a094
-- title:
--   damped Raise intertwines (Discrete.Radial.Damping)
-- statement:
--   In the `CVQKD.Discrete.Radial.Damping` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.dampedRaise_intertwines`) establishes the formalized property **damped Raise intertwines** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.dampedRaise_intertwines` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.dampedRaise_intertwines (n : ℕ) (A B : Space (ABModes n) →L[ℂ] Space (ABModes n)) (h : ∀ q x, raisedGrade n q (A x) = B (raisedGrade n q x)) : dampedRaise n ∘L A = B ∘L dampedRaise n`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Damping.lean#L43-L48

import Definitions.hex_8e.hex_99.Def_CVQKD_Discrete_Radial_Damping
import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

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

theorem CVQKD.Discrete.dampedRaise_intertwines (n : ℕ) (A B : Space (ABModes n) →L[ℂ] Space (ABModes n))
    (h : ∀ q x, raisedGrade n q (A x) = B (raisedGrade n q x)) :
    dampedRaise n ∘L A = B ∘L dampedRaise n := by sorry
