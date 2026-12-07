-- Prove2me | solution 2 for GlobalTheory.jumps_exact_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:07:08.053854+00:00
-- url     : https://prove2.me/submissions/ad09185d-0eef-4b4b-b680-ba56a9064781

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_de.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsJumpVIffOfExactCrystallineLatticesStatement
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsExactAdm
import Theorems.hex_14.hex_18.Thm_GlobalTheory_T_isJumpV_iff_of_exact_crystalline_lattices


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW),
    Formalism.MainNotions.CrystallineLiftingBounds.adm23 D HW F ∧ Formalism.MainNotions.LiftingTheory.adm23 D HW F := by
  intro D HW F
  exact ⟨fun l _ K LL => GlobalTheory.T.isJumpV_iff_of_exact_crystalline_lattices l (D.loc l) (D.locA l) (D.locT l) K LL,
    fun l _ K LL => GlobalTheory.T.isJumpV_iff_of_exact_crystalline_lattices l (D.loc l) (D.locA l) (D.locT l) K LL⟩
end GlobalTheory
