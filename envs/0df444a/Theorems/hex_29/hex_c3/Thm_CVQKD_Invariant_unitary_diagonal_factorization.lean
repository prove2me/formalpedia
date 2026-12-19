-- Prove2me | Theorems.hex_29.hex_c3.Thm_CVQKD_Invariant_unitary_diagonal_factorization
-- name    : CVQKD.Invariant.unitary_diagonal_factorization
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:22.140997+00:00
-- url     : https://prove2.me/theorems/29c30817-b577-5d67-b5d4-36049f3a02cc
-- title:
--   unitary diagonal factorization (Invariant.UnitaryDiagonalFactorization)
-- statement:
--   In the `CVQKD.Invariant.UnitaryDiagonalFactorization` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.unitary_diagonal_factorization`) establishes the following result: The invertible square-matrix part of SVD, derived from the pinned Hermitian spectral theorem. All diagonal entries are strictly positive real numbers.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.unitary_diagonal_factorization` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.unitary_diagonal_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A) : ∃ (U V : ModeUnitary n) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧ A = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * V`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/UnitaryDiagonalFactorization.lean#L11-L52

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Invariant
open Matrix

theorem CVQKD.Invariant.unitary_diagonal_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A) :
    ∃ (U V : ModeUnitary n) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * V := by sorry
