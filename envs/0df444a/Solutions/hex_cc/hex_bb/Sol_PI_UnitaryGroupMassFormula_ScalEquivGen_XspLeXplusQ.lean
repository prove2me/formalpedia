-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.XspLeXplusQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:31:45.741415+00:00
-- url     : https://prove2.me/submissions/e7985ab5-8834-4812-a237-667a9baa6e8a

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution {r : ℕ} {T : E} (F : LFlag S r T) : Xsp F ≤ Xplus F := by
  show F.fl.X ≤ F.fl.X ⊔ Submodule.span E {F.fl.z}
  exact le_sup_left
end PI.UnitaryGroupMassFormula.ScalEquivGen
