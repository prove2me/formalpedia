-- Prove2me | solution 1 for PI.ProdFormulaE.ROpen.isOpen_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:53:58.48919+00:00
-- url     : https://prove2.me/submissions/f54166e8-73ea-46d1-bf4a-f13f4af551c9

import Mathlib
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_62.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_IsOpenAddSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.ProdFormulaE PI.ProdFormulaE.ROpen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.ProdFormulaE.ROpen
theorem _root_.solution : IsOpen ((𝒪[F] : Subring F) : Set F) :=
  Valuation.isOpen_integer (v := ValuativeRel.valuation F)
end PI.ProdFormulaE.ROpen
