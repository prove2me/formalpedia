-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DCalc2H.hasDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:39:54.165571+00:00
-- url     : https://prove2.me/submissions/ff65a327-0695-4b28-8682-ec37c05b60a3

import Definitions.hex_f4.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcE
import Definitions.hex_a5.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HasDeriv
import Theorems.hex_2c.hex_f3.Thm_PositivityTheory_Rg_Sw_Glob_DCalcBH_fF_hasDeriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalc2H
open DCalcH DCalcBH DCalcDH DCalcEH
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.DCalc2H
theorem _root_.solution (c : ℝ) (X : Fin n → ℝ) (P : PX m n) (u : Fin m → Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun t => fF c X P u t) (fF c X (dil c X P) u t) t :=
  fF_hasDeriv c X P u t
end PositivityTheory.Rg.Sw.Glob.DCalc2H
