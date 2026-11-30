-- Prove2me | solution 1 for PositivityTheory.KReal.degW_laNeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:47:56.589208+00:00
-- url     : https://prove2.me/submissions/22cb2f43-814b-4713-903b-3a3378ec3105

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_fa.hex_68.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasW
import Theorems.hex_97.hex_69.Thm_PositivityTheory_KReal_cw_fin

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
namespace PositivityTheory.KReal
theorem _root_.solution {p q r s n m : ℕ} (hq : q ≤ r) (hp : p ≤ s) :
    degW (cPair p q) (laNeg p q r s n m) = q * n + p * m := by
  unfold degW
  rw [Fintype.sum_sum_type]
  simp only [shiftNu, laNeg, add_sub_cancel_right, sub_add_cancel]
  have e : ∀ (P : Prop) [Decidable P] (t : ℕ), |(if P then -(t : ℚ) else 0)| = if P then (t : ℚ) else 0 := by
    intro P _ t
    split_ifs <;> simp
  simp only [e]
  rw [cw_fin hq, cw_fin hp]
end PositivityTheory.KReal
