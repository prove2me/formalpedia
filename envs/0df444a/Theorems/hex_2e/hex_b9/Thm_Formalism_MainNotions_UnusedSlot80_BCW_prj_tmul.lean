-- Prove2me | Theorems.hex_2e.hex_b9.Thm_Formalism_MainNotions_UnusedSlot80_BCW_prj_tmul
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.prj_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:18:35.581402+00:00
-- url     : https://prove2.me/theorems/2eb98c96-59fd-5e8f-98ac-17f3c4f99e06
-- title:
--   BCW: prj tmul
-- statement:
--   The BCW construction uses the prj tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L141-L143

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
variable {G : Type} [Group G] {LL LL' : Type} [Field LL] [Field LL'] [Algebra LL LL']

theorem Formalism.MainNotions.UnusedSlot80.BCW.prj_tmul (φ : LL' →ₗ[LL] LL) {V : Type} [AddCommGroup V] [Module LL V] (a : LL') (v : V) :
    prj φ V (a ⊗ₜ[LL] v) = φ a • v := by sorry
