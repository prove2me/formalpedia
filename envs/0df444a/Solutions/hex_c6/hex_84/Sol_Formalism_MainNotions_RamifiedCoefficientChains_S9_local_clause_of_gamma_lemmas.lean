-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.local_clause_of_gamma_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:52:04.773443+00:00
-- url     : https://prove2.me/submissions/482f2362-3bf8-4af7-a838-0932021386a4

import Definitions.hex_f1.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DerivativeProdSubEval
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
import Definitions.hex_ea.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfGammaLemmas
import Theorems.hex_e3.hex_f5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemmaGs_L
import Theorems.hex_77.hex_5f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemmaG_of_sharp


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
    (Cm : CmpOf D.loc D.locA HW F) (CR CA CB CK C₀ : ℝ)
    (hA : Formalism.MainNotions.CrystallineLiftingInputs.admitted D HW F Cm CR CA CB CK C₀) (hC4 : Formalism.MainNotions.N.LetterConditionGlobal D HW F)
    (h56 : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hg : Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(K0 K))], WachGammaDerivation ((HW l).W K 1 LL hg))
    (hGA : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hg : Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(K0 K))], LemGA ((HW l).W K 1 LL hg)) :
    Formalism.MainNotions.CrystallineLiftingInputs.adm18 D HW F Cm := by
  intro l _ K LL hg _
  exact lemmaG_of_sharp _ (lemmaGs_L D HW F Cm CR CA CB CK C₀ hA hC4 h56 hGA l K LL hg)
end Formalism.MainNotions.RamifiedCoefficientChains.S9
