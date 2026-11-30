-- Prove2me | Theorems.hex_15.hex_ca.Thm_GlobalTheory_T_fraction_field_transcendence_basis_ext
-- name    : GlobalTheory.T.fraction_field_transcendence_basis_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:24:55.092962+00:00
-- url     : https://prove2.me/theorems/15caae34-aeab-4739-a557-776c5ee4e613
-- title:
--   T: fraction field transcendence basis ext
-- statement:
--   The T construction uses the fraction field transcendence basis ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FractionFieldTranscendenceBasisExtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FractionFieldTranscendenceBasisExtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_51.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FractionFieldTranscendenceBasisExt
import Mathlib
import Definitions.hex_4a.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FractionFieldTranscendenceBasisExtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fraction_field_transcendence_basis_ext : ∀ (K : Type) [Field K] [CharZero K] (d : ℕ) (A : Type) [CommRing A] [IsDomain A] [Algebra K A] (t : Fin d → A), Function.Injective (MvPolynomial.aeval t : MvPolynomial (Fin d) K →ₐ[K] A) → (∀ a : A, ∃ f g : MvPolynomial (Fin d) K, IsUnit (MvPolynomial.aeval t g) ∧ a * MvPolynomial.aeval t g = MvPolynomial.aeval t f) → ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra A B] [Algebra K B] [IsScalarTower K A B] [Module.Finite A B], Function.Injective (algebraMap A B) → ∀ (F L : Type) [Field F] [Field L] [Algebra A F] [IsFractionRing A F] [Algebra B L] [IsFractionRing B L] [Algebra F L] [Algebra A L] [IsScalarTower A F L] [IsScalarTower A B L] [Algebra K L] [IsScalarTower K B L] (D : Fin d → Derivation K L L), (∀ k j, D k (algebraMap A L (t j)) = if k = j then 1 else 0) → ∀ (m : ℕ) (κ : Fin m ↪ Fin d) (c : B) (b : Fin m → B), ∃ a : A, algebraMap A F a = Algebra.trace F L (algebraMap B L c * (Matrix.of fun k l => D (κ k) (algebraMap B L (b l))).det) := by sorry
