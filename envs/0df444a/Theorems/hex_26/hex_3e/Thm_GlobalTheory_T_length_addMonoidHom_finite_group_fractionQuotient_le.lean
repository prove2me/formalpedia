-- Prove2me | Theorems.hex_26.hex_3e.Thm_GlobalTheory_T_length_addMonoidHom_finite_group_fractionQuotient_le
-- name    : GlobalTheory.T.length_addMonoidHom_finite_group_fractionQuotient_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:55:51.953011+00:00
-- url     : https://prove2.me/theorems/263e78da-bb1b-4e2d-83a6-358ce488d137
-- title:
--   T: length add Monoid Hom finite group fraction Quotient le
-- statement:
--   The T construction uses the length add Monoid Hom finite group fraction Quotient le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthAddMonoidHomFiniteGroupFractionQuotientLeStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthAddMonoidHomFiniteGroupFractionQuotientLeStatement.lean#L7-L12

import Mathlib
import Definitions.hex_10.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthAddMonoidHomFiniteGroupFractionQuotientLe
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_c9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthAddMonoidHomFiniteGroupFractionQuotientLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.NG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.length_addMonoidHom_finite_group_fractionQuotient_le : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] (M : Type) [AddCommGroup M] [Module O M] (eM : M ≃ₗ[O] KO O)
    (A : Type) [AddCommGroup A] [Finite A],
    Module.length O (A →+ M) ≤
      Module.length O (O ⧸ Ideal.span {(l : O)}) * (padicValNat l (Nat.card A) : ℕ∞) := by sorry
