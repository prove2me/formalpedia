-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.frobenius_power_congruence_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:37.004511+00:00
-- url     : https://prove2.me/submissions/bc2702c5-9c5c-4f1d-8a3b-bef2453cd393

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Theorems.hex_29.hex_43.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_frobenius_power_congruence_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
open Formalism.MainNotions.UnusedSlot80
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    {CR CA CB CK : ℝ} (hA : Formalism.MainNotions.RamifiedCoefficientChains.admitted D HW F Cm CR CA CB CK) : FrobeniusExpansionCongruence D HW F Cm :=
  frobenius_power_congruence_local D HW F Cm hA.1
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
