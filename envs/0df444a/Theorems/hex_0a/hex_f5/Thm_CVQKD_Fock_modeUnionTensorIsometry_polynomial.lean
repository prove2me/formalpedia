-- Prove2me | Theorems.hex_0a.hex_f5.Thm_CVQKD_Fock_modeUnionTensorIsometry_polynomial
-- name    : CVQKD.Fock.modeUnionTensorIsometry_polynomial
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:21.993344+00:00
-- url     : https://prove2.me/theorems/0af51a0e-d250-57c8-b672-36c89fd1a7df
-- title:
--   mode Union Tensor Isometry polynomial (Fock.Tensor)
-- statement:
--   In the `CVQKD.Fock.Tensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.modeUnionTensorIsometry_polynomial`) establishes the following result: Multiplying finite polynomials on disjoint physical modes is their actual tensor product.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 3 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.modeUnionTensorIsometry_polynomial` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.modeUnionTensorIsometry_polynomial (p : MvPolynomial M ℂ) (q : MvPolynomial N ℂ) : modeUnionTensorIsometry (polynomialVector p ⊗ₜ[ℂ] polynomialVector q) = polynomialVector (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Tensor.lean#L162-L181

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

theorem CVQKD.Fock.modeUnionTensorIsometry_polynomial (p : MvPolynomial M ℂ) (q : MvPolynomial N ℂ) :
    modeUnionTensorIsometry (polynomialVector p ⊗ₜ[ℂ] polynomialVector q) =
      polynomialVector (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q) := by sorry
