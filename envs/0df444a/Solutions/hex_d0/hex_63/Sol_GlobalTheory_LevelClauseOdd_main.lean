-- Prove2me | solution 1 for GlobalTheory.LevelClauseOdd.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:52:20.231604+00:00
-- url     : https://prove2.me/submissions/92b87215-2f25-43bd-9a5c-4149e6a3da5d

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
import Definitions.hex_e4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPointOverLetter
import Theorems.hex_a0.hex_62.Thm_GlobalTheory_LevelClauseOdd_clause_at_levels
import Theorems.hex_42.hex_86.Thm_GlobalTheory_LevelClauseOdd_torsion_transitive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.LevelClauseOdd
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace GlobalTheory.LevelClauseOdd
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), Formalism.MainNotions.DeltaInvariantLattices.P4 D HW F Cm → Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F →
    ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : Loc.CaseA K LL),
      Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration ((HW l).W K 1 LL hA.2.2) ∧
        Formalism.MainNotions.N.Pv.LocalLengthBound.PtTrans ((HW l).W K 1 LL hA.2.2) :=
  fun D HW F Cm h4 h9 l _ K LL hA =>
    ⟨clause_at_levels D HW F Cm h4 h9 l K LL hA, torsion_transitive D HW F h9 l K LL hA⟩
end GlobalTheory.LevelClauseOdd
