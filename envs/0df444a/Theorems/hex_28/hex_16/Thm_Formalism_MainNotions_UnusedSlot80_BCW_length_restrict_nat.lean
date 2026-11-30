-- Prove2me | Theorems.hex_28.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_BCW_length_restrict_nat
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.length_restrict_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:51:20.393998+00:00
-- url     : https://prove2.me/theorems/28163661-c125-5d61-bb7e-07d20213464e
-- title:
--   BCW: length restrict nat
-- statement:
--   The BCW construction uses the length restrict nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L15-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L15-L61

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] [IsLocalRing O']

theorem Formalism.MainNotions.UnusedSlot80.BCW.length_restrict_nat (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module O' M] [Module O M]
    [IsScalarTower O O' M], Module.length O' M = n →
    Module.length O M = Module.length O (O' ⧸ IsLocalRing.maximalIdeal O') * n := by sorry
