-- Prove2me | Theorems.hex_23.hex_47.Thm_GlobalTheory_HomLen_length_cyclic_le
-- name    : GlobalTheory.HomLen.length_cyclic_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:58:18.290799+00:00
-- url     : https://prove2.me/theorems/23479819-3555-5e31-9b31-f155849c51a5
-- title:
--   Hom Len: length cyclic le
-- statement:
--   The Hom Len construction uses the length cyclic le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthAddMonoidHomFiniteGroupFractionQuotientLe.lean#L89-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthAddMonoidHomFiniteGroupFractionQuotientLe.lean#L89-L130

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_10.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthAddMonoidHomFiniteGroupFractionQuotientLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.NG
open GlobalTheory GlobalTheory.HomLen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.HomLen.length_cyclic_le (l : ℕ) [Fact l.Prime] [Algebra ℤ_[l] O] {M : Type} [AddCommGroup M]
    [Module O M] (eM : M ≃ₗ[O] KO O) {A : Type} [AddCommGroup A] (a : A) (p : ℕ)
    [Fact p.Prime] (ha : addOrderOf a = p) :
    Module.length O ((AddSubgroup.zmultiples a) →+ M) ≤
      if p = l then Module.length O (O ⧸ Ideal.span {(l : O)}) else 0 := by sorry
