-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_lowL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:26.551212+00:00
-- url     : https://prove2.me/submissions/ec5757e5-95c1-4d10-9836-50e01f5655e4

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_84.hex_67.Thm_PositivityTheory_KReal_Delta_dl_mulL
import Theorems.hex_49.hex_c5.Thm_PositivityTheory_KReal_Delta_dl_pdL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace TensorProduct
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Delta
variable {p q r s : ℕ}
namespace PositivityTheory.KReal.Delta
theorem _root_.solution (a : Ix p q) (k : Fin r) (f : Pol p q r s) :
    dl p q r s (lowB (a, Sum.inl k) f) =
      (lowB ((a, Sum.inl k) : Ln p q r 0)).rTensor _ (dl p q r s f) := by
  obtain a | a := a <;> simp [lowB, linePos, dl_pdL, dl_mulL]
end PositivityTheory.KReal.Delta
