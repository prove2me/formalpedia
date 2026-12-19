-- Prove2me | Theorems.hex_0f.hex_03.Thm_CVQKD_Discrete_rankSum_le
-- name    : CVQKD.Discrete.rankSum_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:46.331327+00:00
-- url     : https://prove2.me/theorems/0f03b60e-4a2f-58c9-9d46-3108dec180fd
-- title:
--   rank Sum le (Discrete.Gaussian.Sampled)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Sampled` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.rankSum_le`) establishes the formalized property **rank Sum le** within the Gaussian-reference amplitude, disturbance, frame, and recovered-state constructions for discrete modulation framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.rankSum_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.rankSum_le (q : I → H) (W : Space (Fin n) →L[ℂ] H) (c : ℝ) (hb : ∀ x, ∑ i, ‖inner ℂ (q i) x‖^2 ≤ c * ‖adjoint W x‖^2) : (∑ i, rankOne ℂ (q i) (q i)) ≤ c • (W ∘L adjoint W)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Sampled.lean#L54-L75

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {I : Type*} [Fintype I]

theorem CVQKD.Discrete.rankSum_le (q : I → H) (W : Space (Fin n) →L[ℂ] H)
    (c : ℝ) (hb : ∀ x, ∑ i, ‖inner ℂ (q i) x‖^2 ≤ c * ‖adjoint W x‖^2) :
    (∑ i, rankOne ℂ (q i) (q i)) ≤ c • (W ∘L adjoint W) := by sorry
