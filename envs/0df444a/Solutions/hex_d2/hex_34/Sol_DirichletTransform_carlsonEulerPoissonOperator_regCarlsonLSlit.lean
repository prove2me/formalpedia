-- Prove2me | solution 1 for DirichletTransform.carlsonEulerPoissonOperator_regCarlsonLSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:43:19.88656+00:00
-- url     : https://prove2.me/submissions/6ce5fdcc-e24e-4a36-a2e9-794b8ae60a3a

module
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
public import Definitions.hex_9c.hex_cd.Def_Carlson_L_EulerPoisson
public import Theorems.hex_d3.hex_53.Thm_DirichletTransform_analyticAt_carlsonEulerPoissonOperator_regCarlsonLSlit_comp
public import Theorems.hex_86.hex_9a.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_mvBetaConvergent
public import Theorems.hex_68.hex_0e.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonLIntegral
public import Theorems.hex_30.hex_b7.Thm_DirichletTransform_carlsonRVariableDomain_subset_slitDomain
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_17.hex_ca.Thm_DirichletTransform_isOpen_carlsonRVariableDomain
public import Theorems.hex_64.hex_04.Thm_DirichletTransform_regCarlsonLSlit_eq_integral
public import Theorems.hex_3f.hex_98.Thm_SeveralComplexVariables_partialDeriv_congr

section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem eulerPoisson_regCarlsonLSlit_of_native (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (regCarlsonLSlit t b) = 0 := by
  have hfirst (k : ι) {w : ι → ℂ} (hw : w ∈ carlsonRVariableDomain) :
      carlsonPartialDeriv k (regCarlsonLSlit t b) w =
        carlsonPartialDeriv k (regCarlsonLIntegral t b) w := by
    apply SeveralComplexVariables.partialDeriv_congr
    filter_upwards [isOpen_carlsonRVariableDomain.mem_nhds hw] with v hv
    exact regCarlsonLSlit_eq_integral t hv hb
  have hsecond : carlsonPartialDeriv i (carlsonPartialDeriv j (regCarlsonLSlit t b)) z =
      carlsonPartialDeriv i (carlsonPartialDeriv j (regCarlsonLIntegral t b)) z := by
    apply SeveralComplexVariables.partialDeriv_congr
    filter_upwards [isOpen_carlsonRVariableDomain.mem_nhds hz] with w hw
    exact hfirst j hw
  unfold carlsonEulerPoissonOperator
  rw [hsecond, hfirst i hz, hfirst j hz]
  exact carlsonEulerPoissonOperator_regCarlsonLIntegral t hb hz i j
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (regCarlsonLSlit t b) = 0 := by
  have hright {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
      carlsonEulerPoissonOperator i j b z (regCarlsonLSlit t b) = 0 := by
    have ha : AnalyticOnNhd ℂ (fun b => carlsonEulerPoissonOperator i j b z (regCarlsonLSlit t b)) univ :=
      fun _ _ => analyticAt_carlsonEulerPoissonOperator_regCarlsonLSlit_comp
        analyticAt_const analyticAt_id analyticAt_const (carlsonRVariableDomain_subset_slitDomain hz) i j
    exact congrFun (analyticOnNhd_eq_of_eqOn_mvBetaConvergent ha analyticOnNhd_const
      (fun _ hb => eulerPoisson_regCarlsonLSlit_of_native t hb hz i j)) b
  have ha : AnalyticOnNhd ℂ (fun z => carlsonEulerPoissonOperator i j b z (regCarlsonLSlit t b))
      carlsonRSlitDomain := fun _ hz => analyticAt_carlsonEulerPoissonOperator_regCarlsonLSlit_comp
        analyticAt_const analyticAt_const analyticAt_id hz i j
  exact eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane ha analyticOnNhd_const (fun _ hw => hright hw) hz
end DirichletTransform
