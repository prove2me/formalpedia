-- Prove2me | Theorems.hex_20.hex_ee.Thm_GlobalTheory_T_selfDual_hermitianLattice_exists_nonzero_pairing
-- name    : GlobalTheory.T.selfDual_hermitianLattice_exists_nonzero_pairing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:55:30.398916+00:00
-- url     : https://prove2.me/theorems/20ee9b3d-183c-5369-9272-94d07c6528c8
-- title:
--   T: self Dual hermitian Lattice exists nonzero pairing
-- statement:
--   The T construction uses the self Dual hermitian Lattice exists nonzero pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualHermitianLatticeExistsNonzeroPairingStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualHermitianLatticeExistsNonzeroPairingStatement.lean#L9-L13

import Mathlib
import Definitions.hex_cd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualHermitianLatticeExistsNonzeroPairing
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualHermitianLatticeExistsNonzeroPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.selfDual_hermitianLattice_exists_nonzero_pairing : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    (∀ e, σ (σ e) = e) → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)), L.FG →
    (∀ i j, σ (J j i) = J i j) → (∀ y, y ∈ L ↔ ∀ x ∈ L, IsIntegral ℤ (form σ J y x)) →
    ∀ x : Fin n → E, x ≠ 0 → ∃ z ∈ L, form σ J z x ≠ 0 := by sorry
