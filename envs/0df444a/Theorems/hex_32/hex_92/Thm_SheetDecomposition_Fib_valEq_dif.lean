-- Prove2me | Theorems.hex_32.hex_92.Thm_SheetDecomposition_Fib_valEq_dif
-- name    : SheetDecomposition.Fib.valEq_dif
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:50:24.459358+00:00
-- url     : https://prove2.me/theorems/3292586a-2def-59de-bae8-44f6c3ee47aa
-- title:
--   Fib: val Eq dif
-- statement:
--   The Fib construction uses the val Eq dif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFib.lean#L149-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFib.lean#L149-L162

import Definitions.hex_a2.hex_35.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibA
import Definitions.hex_18.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumSymm
import Definitions.hex_9e.hex_20.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open SheetDecomposition.Fib
variable {Ψ : Type} {p q : ℕ} {K : Type}
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {y : (Σ b, ι b) → Ω} {y' : (Σ b, ι' b) → Ω}

theorem SheetDecomposition.Fib.valEq_dif (hy : ∀ b, ∃ i, y ⟨b, i⟩ ≠ 0) (hy' : ∀ b, ∃ i, y' ⟨b, i⟩ ≠ 0) {n : ℕ} {st : Fin n → K → ℤ}
    {st' : Fin n → K' → ℤ} (h : ∀ m, ValEq k y (st m) y' (st' m)) (m : Fin n) : ValEq k y (dif st m) y' (dif st' m) := by sorry
