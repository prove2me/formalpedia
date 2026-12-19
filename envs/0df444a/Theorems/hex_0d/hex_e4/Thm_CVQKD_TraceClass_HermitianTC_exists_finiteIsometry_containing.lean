-- Prove2me | Theorems.hex_0d.hex_e4.Thm_CVQKD_TraceClass_HermitianTC_exists_finiteIsometry_containing
-- name    : CVQKD.TraceClass.HermitianTC.exists_finiteIsometry_containing
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:42.371723+00:00
-- url     : https://prove2.me/theorems/0de4a16d-eee9-5a86-b648-02964fc28cd9
-- title:
--   exists finite Isometry containing (TraceClass.TraceNormCharacterization)
-- statement:
--   In the `CVQKD.TraceClass.TraceNormCharacterization` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.exists_finiteIsometry_containing`) establishes the following result: Every finite collection of vectors belongs to one finite isometric image.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.exists_finiteIsometry_containing` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.exists_finiteIsometry_containing (s : Finset H) : ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H), ∀ x ∈ s, ∃ y, J y = x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormCharacterization.lean#L32-L47

import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
omit [CompleteSpace H]

theorem CVQKD.TraceClass.HermitianTC.exists_finiteIsometry_containing (s : Finset H) :
    ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
      ∀ x ∈ s, ∃ y, J y = x := by sorry
