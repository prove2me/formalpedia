-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E2.kerH_eq_of_isROp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:18:44.003967+00:00
-- url     : https://prove2.me/submissions/1eeaf335-e74b-4bd1-bd36-e02ebaf11fbe

import Definitions.hex_d9.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OrthogonalKeepingHolds
import Definitions.hex_ad.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_ConvEqOfIsROp
import Theorems.hex_c8.hex_69.Thm_PositivityTheory_Rg_BcB_E2_ker_eq_of_isOp
import Theorems.hex_23.hex_b1.Thm_PositivityTheory_Rg_BcB_E1_ratProper_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} {ι : Type} [Fintype ι]
namespace PositivityTheory.Rg.BcB.E2
theorem _root_.solution (D : Dom E a b) {Φ Φ' : Matrix ι ι (H E a b → ℂ)} {T : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D}
    (h : IsTestM Φ) (h' : IsTestM Φ') (hT : IsROp D Φ T) (hT' : IsROp D Φ' T) (i j : ι) (x y : H E a b) :
    kerH (Φ i j) x y = kerH (Φ' i j) x y := ker_eq_of_isOp (ctx ratProper_holds D) h h' hT hT' i j x y
end PositivityTheory.Rg.BcB.E2
