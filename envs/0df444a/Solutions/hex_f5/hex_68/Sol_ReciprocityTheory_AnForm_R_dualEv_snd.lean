-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.dualEv_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T12:09:16.978803+00:00
-- url     : https://prove2.me/submissions/e336db9d-cca4-4e4a-8576-e30fd5bc2d02

import Mathlib
import Definitions.hex_1b.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_JacChart
import Definitions.hex_2a.hex_61.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_ExistsAnalyticGraphChartMvPolynomial
import Definitions.hex_21.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_AnChartA
import Theorems.hex_2d.hex_85.Thm_ReciprocityTheory_AnForm_R_dualEv_fst_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (p v : Fin n → ℂ) (h : MvPolynomial (Fin n) ℂ) :
    (dualEv p v h).snd = ∑ j, eval p (pderiv j h) * v j := (dualEv_fst_snd p v h).2
end ReciprocityTheory.AnForm.R
