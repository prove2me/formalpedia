-- Prove2me | Theorems.hex_1e.hex_dd.Thm_P2M_GlobalTheory_T_hilbert90_baseChange__7d1f980bc56f
-- name    : P2M_GlobalTheory_T_hilbert90_baseChange__7d1f980bc56f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:37.144783+00:00
-- url     : https://prove2.me/theorems/1edd591c-fc92-44a8-b060-4966eee400b6
-- title:
--   P2 M Global Theory T hilbert90 base Change  7d1f980bc56f: P2 M Global Theory T hilbert90 base Change  7d1f980bc56f
-- statement:
--   The P2 M Global Theory T hilbert90 base Change  7d1f980bc56f construction uses the P2 M Global Theory T hilbert90 base Change  7d1f980bc56f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/Hilbert90BaseChangeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/Hilbert90BaseChangeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cc.hex_35.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90BaseChange
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_fc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90BaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_hilbert90_baseChange__7d1f980bc56f : ∀ (F E K : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [Field K] [Algebra F K] (τ : E ≃ₐ[F] E) (m : ℕ), orderOf τ = m → ∀ x : K ⊗[F] E, ∏ i ∈ Finset.range m, (Algebra.TensorProduct.map (AlgHom.id K K) (τ : E →ₐ[F] E))^[i] x = 1 → ∃ z : (K ⊗[F] E)ˣ, x * Algebra.TensorProduct.map (AlgHom.id K K) (τ : E →ₐ[F] E) z = z := by sorry

alias «GlobalTheory».«T».«hilbert90_baseChange'» := P2M_GlobalTheory_T_hilbert90_baseChange__7d1f980bc56f
