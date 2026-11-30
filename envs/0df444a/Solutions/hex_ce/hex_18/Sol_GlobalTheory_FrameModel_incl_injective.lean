-- Prove2me | solution 1 for GlobalTheory.FrameModel.incl_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:17:21.5688+00:00
-- url     : https://prove2.me/submissions/ad71c88e-8170-4172-ad2d-96be39722c20

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) (h : ℕ) :
    Function.Injective (incl C h : (Fin h → O) → (Fin h → C)) := by
  intro u u' e
  funext i
  exact hv.hom_inj (congrFun e i)
end GlobalTheory.FrameModel
