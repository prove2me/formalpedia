-- Prove2me | solution 1 for PositivityTheory.KReal.Harm.mp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:45:57.433856+00:00
-- url     : https://prove2.me/submissions/150145c5-e597-4550-b8e5-947a8245e639

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_8f.hex_09.Thm_PositivityTheory_KReal_Harm_hc_ext
import Theorems.hex_f3.hex_12.Thm_PositivityTheory_KReal_Harm_mp_hc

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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Harm
variable {σ : Type}
namespace PositivityTheory.KReal.Harm
theorem _root_.solution (g : MvPolynomial σ ℂ) : minusPart (0 : Module.End ℂ (MvPolynomial σ ℂ)) g = 0 := by
  apply hc_ext
  intro d
  simp [mp_hc]
end PositivityTheory.KReal.Harm
