-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.eval_bind_lift_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:41:57.694629+00:00
-- url     : https://prove2.me/submissions/6b6016e0-3636-43f9-9a8a-c4cacc7cb673

import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Definitions.hex_3b.hex_6b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOffOfIsOpen
import Theorems.hex_69.hex_5a.Thm_ReciprocityTheory_AnForm_R_WData_lift_mem
import Theorems.hex_1b.hex_71.Thm_ReciprocityTheory_AnForm_R_WData_mem_projB_iff_lift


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
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (hD : IsMultiHomogIdeal D) (f : MvPolynomial (Σ k, ι k) ℂ)
    (hzero : ∀ z ∈ conePts P, eval z f = 0 → z ∈ conePts D)
    (c : w.Idx) (x : w.M) (hx : x ∈ w.src c)
    (hxB : w.π.base x.1 ∉ (projB P D hP : Set (projX P hP))) :
    eval (w.coord c x) (bind₁ (w.lift c) f) ≠ 0 := by
  have h1 : eval (w.coord c x) (bind₁ (w.lift c) f) =
      eval (fun q => eval (w.coord c x) (w.lift c q)) f := by
    show aeval (w.coord c x) (bind₁ (w.lift c) f) = aeval (fun q => aeval (w.coord c x) (w.lift c q)) f
    exact aeval_bind₁ _ _ _
  rw [h1]
  intro h0
  exact hxB ((w.mem_projB_iff_lift hD c x hx).mpr (hzero _ (w.lift_mem c x hx) h0))
end ReciprocityTheory.AnForm.R.WData
