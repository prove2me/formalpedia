-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_cpow_carlsonAffineForm_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:17:06.308015+00:00
-- url     : https://prove2.me/submissions/e997a447-0519-4027-91a4-a0a8ad47a4e3

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Theorems.hex_c3.hex_52.Thm_DirichletTransform_HasDerivAt_comp_carlsonAffineForm_update
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) (i : ι) :
    HasDerivAt (fun w ↦ carlsonAffineForm (Function.update z i w) u ^ t)
      ((u i : ℂ) * (t * carlsonAffineForm z u ^ (t - 1))) (z i) := by
  exact HasDerivAt.comp_carlsonAffineForm_update i
    (Complex.hasStrictDerivAt_cpow_const
      (carlsonAffineForm_mem_slitPlane hz hu)).hasDerivAt
end DirichletTransform
