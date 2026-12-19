-- Prove2me | Theorems.hex_03.hex_22.Thm_CVQKD_Fock_modeUnionTensorIsometry_ket
-- name    : CVQKD.Fock.modeUnionTensorIsometry_ket
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:01.751481+00:00
-- url     : https://prove2.me/theorems/0322d0dc-e87e-52b8-adad-8d94fece0721
-- title:
--   mode Union Tensor Isometry ket (Fock.Tensor)
-- statement:
--   In the `CVQKD.Fock.Tensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.modeUnionTensorIsometry_ket`) establishes the following result: The isometry maps the two physical occupation kets to their combined ket.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.modeUnionTensorIsometry_ket` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.modeUnionTensorIsometry_ket (d : Occupation M) (e : Occupation N) : modeUnionTensorIsometry (occupationKet d ⊗ₜ[ℂ] occupationKet e) = occupationKet (d.sumElim e)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Tensor.lean#L146-L160

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor

noncomputable section
/-! Concrete product-coordinate embedding of the algebraic Hilbert tensor product.
No completeness or surjectivity of the algebraic tensor product is asserted. -/
open scoped TensorProduct
open CVQKD
open CVQKD.Fock
variable {ι κ : Type*}
variable {M N : Type*}
variable [DecidableEq M] [DecidableEq N]

theorem CVQKD.Fock.modeUnionTensorIsometry_ket (d : Occupation M) (e : Occupation N) :
    modeUnionTensorIsometry (occupationKet d ⊗ₜ[ℂ] occupationKet e) =
      occupationKet (d.sumElim e) := by sorry
