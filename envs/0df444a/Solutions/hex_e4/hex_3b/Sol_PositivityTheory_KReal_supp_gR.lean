-- Prove2me | solution 1 for PositivityTheory.KReal.supp_gR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:10:17.183548+00:00
-- url     : https://prove2.me/submissions/51be9c6d-f4b1-492a-af94-3a848377671e

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_93.hex_a9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSupp
import Theorems.hex_12.hex_a6.Thm_PositivityTheory_KReal_supp_lp
import Theorems.hex_5c.hex_dd.Thm_PI_FJMP_ker_of_hw
import Theorems.hex_4d.hex_d1.Thm_PI_FJMP_ne_of_posC
import Theorems.hex_20.hex_81.Thm_PI_FJMP_rightRootOperator_eq_signedPolarization
import Theorems.hex_cb.hex_e9.Thm_PI_WFJM_fockAct2_Eab
import Theorems.hex_fd.hex_0e.Thm_PI_WFJM_ne_of_posC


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
variable {p q r s : ℕ} {ν : Ix r s → ℚ} {g : Pol p q r s}
namespace PositivityTheory.KReal
theorem _root_.solution (hg : IsHW (fockAct2 p q r s) ν g) {c d : Ix r s} (h : posC c d) :
    PI.FJMP.gR (fun a : Ix p q => ((a, c) : Ln p q r s)) (fun a => (a, d))
      (fun a => linePos ((a, c) : Ln p q r s)) g = 0 := by
  have hg' : g ≠ 0 ∧ g ∈ hwSub (fockAct2 p q r s) ν := hg
  have hcd : c ≠ d := PI.FJMP.ne_of_posC h
  have h0 := PI.FJMP.ker_of_hw hg'.2 c d h
  rw [PI.WFJM.fockAct2_Eab] at h0
  rw [← PI.FJMP.rightRootOperator_eq_signedPolarization c d hcd (fun a => supp_lp h a) g]
  have e : (∑ a : Ix p q, omE ((a, c) : Ln p q r s) (a, d)) = PI.FJM.rai2 c d := by
    unfold PI.FJM.rai2
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold omE
    rw [if_neg (fun hh => hcd (Prod.ext_iff.mp hh).2), add_zero]
  rw [← e]
  exact h0
end PositivityTheory.KReal
