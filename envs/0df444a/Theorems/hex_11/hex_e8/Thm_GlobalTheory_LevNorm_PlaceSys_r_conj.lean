-- Prove2me | Theorems.hex_11.hex_e8.Thm_GlobalTheory_LevNorm_PlaceSys_r_conj
-- name    : GlobalTheory.LevNorm.PlaceSys.r_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:27:13.745213+00:00
-- url     : https://prove2.me/theorems/11e83c65-86c2-509a-b854-c5d881100f1f
-- title:
--   Place Sys: r conj
-- statement:
--   The Place Sys construction uses the r conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean#L199-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean#L199-L212

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
attribute [instance] PlaceSys.fK
open GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r)
variable {σ : A →+* A}

theorem GlobalTheory.LevNorm.PlaceSys.r_conj (hσ : ∀ a, σ (σ a) = a) (hS : ∀ a ∈ S, σ a ∈ S) {Q Q' : P} (h : σ (Z.e Q) = Z.e Q') (s : S) (hs : r Q s = 0) :
    r Q' ⟨σ s, hS _ s.2⟩ = 0 := by sorry
