-- Prove2me | solution 1 for PositivityTheory.KReal.Harm.sb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:58:56.579292+00:00
-- url     : https://prove2.me/submissions/2f9d6bf4-3529-4bae-8486-c354240a27b5

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_3f.hex_74.Thm_PI_FockOneDegW_Core_side_sb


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
namespace PositivityTheory.KReal.Harm
theorem _root_.solution {m n : ℕ} (a b : Ix m n) : sameBlock a b ↔ a.isLeft = b.isLeft :=
  PI.FockOneDegW.Core.side_sb a b
end PositivityTheory.KReal.Harm
