-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:07:40.897985+00:00
-- url     : https://prove2.me/submissions/ac78e41b-fa49-4106-8853-5918bd5a61b6

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_71.hex_24.Thm_ReciprocityTheory_AnForm_R_WData_trans_strong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (c c' : w.Idx) (x : w.M) (hx : x ∈ w.src c ∩ w.src c') :
    ∃ (q : MvPolynomial (Fin (w.pres c.1 c.2).n) ℂ)
      (F : Fin (w.pres c'.1 c'.2).n → MvPolynomial (Fin (w.pres c.1 c.2).n) ℂ),
      eval (w.coord c x) q ≠ 0 ∧ ∀ y ∈ w.src c ∩ w.src c', eval (w.coord c y) q ≠ 0 →
        ∀ l, w.coord c' y l * eval (w.coord c y) q = eval (w.coord c y) (F l) := by
  obtain ⟨q, F, hq, hF⟩ := w.trans_strong c c' x hx
  exact ⟨q, F, hq, fun y hy hne => (hF y hy.1 hne).2⟩
end ReciprocityTheory.AnForm.R.WData
