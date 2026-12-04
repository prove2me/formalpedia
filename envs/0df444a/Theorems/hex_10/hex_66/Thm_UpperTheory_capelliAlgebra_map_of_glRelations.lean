-- Prove2me | Theorems.hex_10.hex_66.Thm_UpperTheory_capelliAlgebra_map_of_glRelations
-- name    : UpperTheory.capelliAlgebra_map_of_glRelations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:09:58.732389+00:00
-- url     : https://prove2.me/theorems/1066c3ae-e4a8-565e-b72b-288013b75aef
-- title:
--   Upper Theory: capelli Algebra map of gl Relations
-- statement:
--   The Upper Theory construction uses the capelli Algebra map of gl Relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CapelliAlgebraMapOfGlRelations.lean#L38-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CapelliAlgebraMapOfGlRelations.lean#L38-L83

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Definitions.hex_00.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterTensorProductLeSupMapCenter
import Definitions.hex_bb.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CapelliAlgebraMapOfGlRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Af.CuspFin

theorem UpperTheory.capelliAlgebra_map_of_glRelations :
    ∀ (n : ℕ) (ι κ : Type), UpperTheory.V.Af.CuspFin.HasUniv ι n → UpperTheory.V.Af.CuspFin.HasUniv κ n → UpperTheory.V.Af.CuspFin.HasUniv (ι ⊕ κ) n := by sorry
