-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.adeleqof_cV_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:29.75095+00:00
-- url     : https://prove2.me/submissions/b190ae6f-efd7-4d13-9f09-0dc8cdd065d6

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Theorems.hex_78.hex_ba.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_pInf_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.G8
theorem _root_.solution (v : InfinitePlace E) (y : Ad E) : cV v (conjAd E y) = starRingEnd ℂ (cV v y) := by
  show pInf E (conjAd E y) v = starRingEnd ℂ (pInf E y v)
  rw [adeleqof_pInf_conj]
  rfl
end PositivityTheory.Rg.BcB.G8
