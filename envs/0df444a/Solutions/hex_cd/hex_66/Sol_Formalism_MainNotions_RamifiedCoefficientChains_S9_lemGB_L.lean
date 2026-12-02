-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.lemGB_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:45:08.790603+00:00
-- url     : https://prove2.me/submissions/92ac6600-c660-4e3c-9a23-08634c3fc946

import Definitions.hex_f1.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DerivativeProdSubEval
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
import Definitions.hex_ea.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfGammaLemmas
import Theorems.hex_3c.hex_31.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemmaGD_cc
import Theorems.hex_35.hex_90.Thm_Formalism_MainNotions_CrystallineLiftingInputs_RToolNum_holds
import Theorems.hex_12.hex_6e.Thm_Formalism_MainNotions_LiftingTheory_lattice_clause_every_situation
import Theorems.hex_d1.hex_10.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGB_of
import Theorems.hex_69.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_Split2_isUnit_pred


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (CR CA CB CK C₀ : ℝ) (hA : Formalism.MainNotions.CrystallineLiftingInputs.admitted D HW F Cm CR CA CB CK C₀)
    (hC4 : Formalism.MainNotions.N.LetterConditionGlobal D HW F)
    (h56 : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hg : Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(K0 K))], WachGammaDerivation ((HW l).W K 1 LL hg)) :
    ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hg : Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(K0 K))], LemGB ((HW l).W K 1 LL hg) := by
  intro l _ K LL hg _
  have hQ := hA.2.2.2.2.2.2.2.2.2.2.2.2.1 l K LL hg
  have h9 := (hA.1 l K 1 LL hg).2.2.2.2.2.2.2.2.1
  refine lemGB_of _ hQ (fun hCA => Formalism.MainNotions.CrystallineLiftingInputs.RToolNum_holds (D.loc l) (HW l) K LL hg hCA)
    (hC4 l K 1 LL hg) h9 (Formalism.MainNotions.LiftingTheory.lattice_clause_every_situation D HW F l K 1 LL hg)
    (fun _ => lemmaGD_cc (HW l) hg) (fun _ => ?_) (h56 l K LL hg)
  rw [(D.loc l).PD_p K]
  exact Formalism.MainNotions.UnusedSlot80.Split2.isUnit_pred l LL
end Formalism.MainNotions.RamifiedCoefficientChains.S9
