-- Prove2me | solution 1 for GlobalTheory.HeightsClauseCompare.heights_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:35:00.061163+00:00
-- url     : https://prove2.me/submissions/ab9d5b69-ed7b-452f-b31a-5137667dbb60

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LocalRingStructure
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LetterSandwichOfFrobMatrices
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CriterionWithoutRoot
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Theorems.hex_63.hex_77.Thm_GlobalTheory_HeightsClauseCompare_heights_iff_loc
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_WachLettersCompare_Q_pow_smul_cancel
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_WachLettersCompare_letE_mul_self
import Theorems.hex_36.hex_07.Thm_GlobalTheory_WachLettersCompare_letE_smul_mem
import Theorems.hex_04.hex_52.Thm_GlobalTheory_WachLettersCompare_mem_Nl_iff
import Theorems.hex_07.hex_72.Thm_GlobalTheory_WachLettersCompare_neZero_letters
import Theorems.hex_ba.hex_3e.Thm_P2M_GlobalTheory_WachLettersCompare__D_smulA_1d6e3a28cb08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightsClauseCompare
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.LocalRingStructure
open GlobalTheory.WachLettersCompare (mem_Nl_iff letE_smul_mem φD_smulA neZero_letters Q_pow_smul_cancel
  letE_mul_self)
namespace GlobalTheory.HeightsClauseCompare
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (C : CmpOf D.loc D.locA HW F) :
    (∀ (l : ℕ) [Fact l.Prime], HeightsFromJumps l (D.loc l) (D.locA l) (HW l) (F l) (C l)) ↔
      P5 D HW F ∧ p5eL D.loc D.locA HW F :=
  ⟨fun h => ⟨fun l _ => ((heights_iff_loc l _ _ _ _ _).1 (h l)).1,
      fun l _ => ((heights_iff_loc l _ _ _ _ _).1 (h l)).2⟩,
    fun h l _ => (heights_iff_loc l _ _ _ _ _).2 ⟨h.1 l, h.2 l⟩⟩
end GlobalTheory.HeightsClauseCompare
