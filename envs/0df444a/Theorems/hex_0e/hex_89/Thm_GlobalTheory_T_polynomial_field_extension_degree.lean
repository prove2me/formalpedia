-- Prove2me | Theorems.hex_0e.hex_89.Thm_GlobalTheory_T_polynomial_field_extension_degree
-- name    : GlobalTheory.T.polynomial_field_extension_degree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:43:09.28837+00:00
-- url     : https://prove2.me/theorems/0e89ddc4-32c3-4b31-b032-d984e271f22e
-- title:
--   T: polynomial field extension degree
-- statement:
--   The T construction uses the polynomial field extension degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PolynomialFieldExtensionDegreeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PolynomialFieldExtensionDegreeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_a8.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolynomialFieldExtensionDegree
import Mathlib
import Definitions.hex_bc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolynomialFieldExtensionDegreeStatement
import Theorems.hex_83.hex_48.Thm_GlobalTheory_CompanionTheory_Relay_polynomial_field_extension_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomial_field_extension_degree : ∀ (κ K L I : Type) [Field κ] [Field K] [Field L] [Algebra K L] (ψ : κ ≃+* K) (T : I → L), AlgebraicIndependent K T → ∃ φ : FractionRing (MvPolynomial I κ) →+* L, (∀ a, φ (algebraMap (MvPolynomial I κ) _ (MvPolynomial.C a)) = algebraMap K L (ψ a)) ∧ (∀ i, φ (algebraMap (MvPolynomial I κ) _ (MvPolynomial.X i)) = T i) ∧ (letI := φ.toAlgebra; Module.finrank (FractionRing (MvPolynomial I κ)) L) = Module.finrank (IntermediateField.adjoin K (Set.range T)) L := by sorry
