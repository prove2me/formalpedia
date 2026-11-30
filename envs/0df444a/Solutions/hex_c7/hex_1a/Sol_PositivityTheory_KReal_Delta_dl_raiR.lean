-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_raiR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:07:38.130245+00:00
-- url     : https://prove2.me/submissions/7ab65eca-9579-464f-9173-e86314feafe7

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_57.hex_26.Thm_PositivityTheory_KReal_Delta_dl_mulR
import Theorems.hex_33.hex_1f.Thm_PositivityTheory_KReal_Delta_dl_pdR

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
theorem _root_.solution (a : Ix p q) (k : Fin s) (f : Pol p q r s) :
    dl p q r s (raiB (a, Sum.inr k) f) =
      (raiB ((a, Sum.inr k) : Ln p q 0 s)).lTensor _ (dl p q r s f) := by
  obtain a | a := a <;> simp [raiB, linePos, dl_pdR, dl_mulR, LinearMap.lTensor_neg]
end PositivityTheory.KReal.Delta
