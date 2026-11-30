-- Prove2me | Theorems.hex_06.hex_d2.Thm_GlobalTheory_LevNorm_PlaceSys_e_mul_mem_iff
-- name    : GlobalTheory.LevNorm.PlaceSys.e_mul_mem_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:33:19.189741+00:00
-- url     : https://prove2.me/theorems/06d25142-7cd8-5424-9442-3c8b59dfeace
-- title:
--   Place Sys: e mul mem iff
-- statement:
--   The Place Sys construction uses the e mul mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean#L71-L75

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

theorem GlobalTheory.LevNorm.PlaceSys.e_mul_mem_iff (Q : P) (a : A) : Z.e Q * a ∈ S ↔ Z.p Q a ∈ Z.O Q := by sorry
