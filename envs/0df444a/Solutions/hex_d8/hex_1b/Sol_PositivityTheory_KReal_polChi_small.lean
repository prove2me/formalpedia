-- Prove2me | solution 1 for PositivityTheory.KReal.polChi_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:54:55.441641+00:00
-- url     : https://prove2.me/submissions/f8a50d34-e53f-4d79-a2fe-9094002fe4ba

import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Definitions.hex_03.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSplit
import Theorems.hex_36.hex_06.Thm_PositivityTheory_KReal_mem_polChi_iff_hw
import Theorems.hex_5a.hex_d9.Thm_highestWeightDegree_le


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
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (c : ℂ) (c0 : ℚ) (hc : c = c0) (d : ℕ)
    (hd : (d : ℚ) < degW (cPair r s) (fun _ : Ix p q => c0)) {g : Pol p q r s}
    (hg : g ∈ homog (Ix p q × Ix r s) d) (hχ : g ∈ polChi p q r s c) : g = 0 := by
  by_contra h0
  have := (highestWeightDegree_le p q r s).1 d (fun _ => c0) g hg ⟨h0, (mem_polChi_iff_hw c c0 hc g).1 hχ⟩
  linarith
end PositivityTheory.KReal
