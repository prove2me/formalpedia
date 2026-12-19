-- Prove2me | Theorems.hex_3d.hex_6a.Thm_CVQKD_Discrete_polarShift_intertwines
-- name    : CVQKD.Discrete.polarShift_intertwines
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:41:42.545731+00:00
-- url     : https://prove2.me/theorems/3d6a6437-1d0f-5d76-91ba-296f0f763a8d
-- title:
--   polar Shift intertwines (Discrete.Radial.Polar)
-- statement:
--   In the `CVQKD.Discrete.Radial.Polar` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.polarShift_intertwines`) establishes the formalized property **polar Shift intertwines** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.polarShift_intertwines` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.polarShift_intertwines (hi : Function.Injective A) (B C : H →L[ℂ] H) (he : A ∘L B = C ∘L A) (he' : A ∘L adjoint B = adjoint C ∘L A) : polarShift A ∘L B = C ∘L polarShift A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Polar.lean#L74-L89

import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_24.hex_5f.Def_CVQKD_Discrete_Radial_Polar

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
variable (A : H →L[ℂ] H)

theorem CVQKD.Discrete.polarShift_intertwines (hi : Function.Injective A) (B C : H →L[ℂ] H)
    (he : A ∘L B = C ∘L A) (he' : A ∘L adjoint B = adjoint C ∘L A) :
    polarShift A ∘L B = C ∘L polarShift A := by sorry
