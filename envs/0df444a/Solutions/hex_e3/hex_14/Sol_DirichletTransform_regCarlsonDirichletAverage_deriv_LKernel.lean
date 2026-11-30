-- Prove2me | solution 1 for DirichletTransform.regCarlsonDirichletAverage_deriv_LKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:18:29.024314+00:00
-- url     : https://prove2.me/submissions/9a6f4575-a948-4c5a-a3ff-627492ddcdc4

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Theorems.hex_96.hex_56.Thm_DirichletTransform_hasDerivAt_carlsonLKernel
public import Theorems.hex_3a.hex_94.Thm_DirichletTransform_continuousOn_carlsonLKernel_affine
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_6e.hex_5d.Thm_ProbabilityTheory_regDirichletIntegral_add
public import Theorems.hex_1c.hex_a1.Thm_ProbabilityTheory_regDirichletIntegral_congr
public import Theorems.hex_99.hex_c0.Thm_ProbabilityTheory_regDirichletIntegral_smul


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonDirichletAverage b z (deriv (carlsonLKernel t)) =
      t * regCarlsonLIntegral (t - 1) b z + regCarlsonRIntegral (t - 1) b z := by
  have hp : ContinuousOn (fun u => carlsonAffineForm z u ^ (t - 1))
      (Convexity.StdSimplex.coordinateSet ℝ ι) :=
    (continuous_carlsonAffineForm z).continuousOn.cpow_const
      (fun _ hu => carlsonAffineForm_mem_slitPlane hz hu)
  change regDirichletIntegral b _ = _
  rw [regDirichletIntegral_congr b (g := fun u =>
    t * carlsonLKernel (t - 1) (carlsonAffineForm z u) + carlsonAffineForm z u ^ (t - 1))
      (fun u hu => (hasDerivAt_carlsonLKernel t (carlsonAffineForm_mem_slitPlane hz hu)).deriv)]
  have hl : ContinuousOn (fun u => t * carlsonLKernel (t - 1) (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) :=
    continuousOn_const.mul (continuousOn_carlsonLKernel_affine (t - 1) hz)
  rw [regDirichletIntegral_add b hl hp hb, regDirichletIntegral_smul]
  rfl
end DirichletTransform
