-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ClassMapPf.classmap_of_frobpin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:32.09641+00:00
-- url     : https://prove2.me/submissions/abb14402-ee06-4f2b-ab21-1ce79207d11a

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
import Theorems.hex_0a.hex_f9.Thm_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapR_of_frobPiN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ClassMapPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34.ClassMapPf
theorem _root_.solution
    (hsK : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ K LL : FinExt l, Good K 1 LL → 1 ≤ sK l K)
    (hF : FrobPiNStep) : ClassMapStep := by
  unfold ClassMapStep
  intro D HW F Cm CA CB CK hA
  have hA' := (show adm1 D HW F Cm ∧ adm2 D HW F ∧ _ from hA)
  exact classMapR_of_frobPiN D HW F Cm hA'.1 hA'.2.1 hsK (hF D HW F Cm CA CB CK hA)
end Formalism.MainNotions.N.Ln34.ClassMapPf
