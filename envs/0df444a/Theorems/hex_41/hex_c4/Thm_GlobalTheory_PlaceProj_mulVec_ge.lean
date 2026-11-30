-- Prove2me | Theorems.hex_41.hex_c4.Thm_GlobalTheory_PlaceProj_mulVec_ge
-- name    : GlobalTheory.PlaceProj.mulVec_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:03:41.919114+00:00
-- url     : https://prove2.me/theorems/41c43fec-099c-5a7d-8337-37881850be92
-- title:
--   Place Proj: mul Vec ge
-- statement:
--   The Place Proj construction uses the mul Vec ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L111-L113

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}

theorem GlobalTheory.PlaceProj.mulVec_ge {n : Type} [Fintype n] {X : Matrix n n C} (hX : ∀ i j, V.Ge 0 (X i j)) {w : ℝ} {v : n → C}
    (hv : ∀ i, V.Ge w (v i)) (i : n) : V.Ge w ((X *ᵥ v) i) := by sorry
