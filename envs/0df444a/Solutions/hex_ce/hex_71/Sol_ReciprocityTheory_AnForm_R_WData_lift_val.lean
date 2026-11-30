-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.lift_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:06:00.965055+00:00
-- url     : https://prove2.me/submissions/00635851-44bb-4fad-9c3b-ad588d1b384c

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_d2.hex_4b.Thm_ReciprocityTheory_AnForm_R_WData_eval_coord_val
import Theorems.hex_f4.hex_0d.Thm_ReciprocityTheory_AnForm_R_WData_pi_closed
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp
import Theorems.hex_84.hex_9e.Thm_ReciprocityTheory_AnForm_R_val_ringHom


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
theorem _root_.solution (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) (q : Σ k, ι k) :
    eval (w.coord c x) (w.lift c q) =
      val (toSpecC hP) (chartCoord hP c.1 q) (w.π.base x.1) (w.pi_mem c x hx) := by
  have := w.lft
  by_cases hq : q.2 = c.1 q.1
  · have e : w.lift c q = 1 := by simp [lift, hq]
    rw [e, map_one]
    obtain ⟨k, i⟩ := q
    simp only at hq
    subst hq
    have e1 : Ideal.Quotient.mk (chartIdeal P c.1) (X ⟨k, c.1 k⟩) = 1 := by
      rw [← map_one (Ideal.Quotient.mk (chartIdeal P c.1)), Ideal.Quotient.eq]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)
    have e2 : chartCoord hP c.1 ⟨k, c.1 k⟩ = 1 := by
      rw [chartCoord, e1, map_one]
    rw [e2]
    obtain ⟨φ, hφ⟩ := val_ringHom (toSpecC hP) (chartOpen hP c.1).1 _ (w.pi_mem c x hx) (w.pi_closed x)
    rw [← hφ, map_one]
  · have e : w.lift c q = X (w.yq c.1 c.2 q) := by simp [lift, hq]
    rw [e, w.eval_coord_val c x hx, w.sec_yq c.1 c.2 q]
    exact (val_comp (w.π ≫ toSpecC hP) (toSpecC hP) w.π rfl (w.le_pres c.1 c.2)
      (chartCoord hP c.1 q) x.1 hx x.2).2
end ReciprocityTheory.AnForm.R.WData
