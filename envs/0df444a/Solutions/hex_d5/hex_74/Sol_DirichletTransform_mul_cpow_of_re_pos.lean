-- Prove2me | solution 1 for DirichletTransform.mul_cpow_of_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:14:18.424273+00:00
-- url     : https://prove2.me/submissions/7f031cbd-63b2-4be8-a218-a4346a962c29

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) (t : ℂ) :
    (a * w) ^ t = a ^ t * w ^ t := by
  have ha0 := slitPlane_ne_zero (carlsonRightHalfPlane_subset_slitPlane ha)
  have hw0 := slitPlane_ne_zero (carlsonRightHalfPlane_subset_slitPlane hw)
  have haarg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have hwarg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have hlog : log (a * w) = log a + log w :=
    Complex.log_mul ha0 hw0 ⟨by linarith [haarg.1, hwarg.1],
      by linarith [haarg.2, hwarg.2]⟩
  rw [cpow_def_of_ne_zero (mul_ne_zero ha0 hw0), cpow_def_of_ne_zero ha0,
    cpow_def_of_ne_zero hw0, hlog, add_mul, exp_add]
end DirichletTransform
