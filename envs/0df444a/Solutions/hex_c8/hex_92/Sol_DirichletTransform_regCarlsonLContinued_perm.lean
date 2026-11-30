-- Prove2me | solution 1 for DirichletTransform.regCarlsonLContinued_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:07:43.125588+00:00
-- url     : https://prove2.me/submissions/045957aa-2266-41c3-be9e-a6e0f52c257b

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Theorems.hex_88.hex_46.Thm_DirichletTransform_analyticAt_regCarlsonLContinued_comp
public import Theorems.hex_86.hex_9a.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_mvBetaConvergent
public import Theorems.hex_a3.hex_08.Thm_DirichletTransform_analyticOnNhd_regCarlsonLContinued
public import Theorems.hex_f8.hex_c8.Thm_DirichletTransform_regCarlsonLContinued_eq_integral
public import Theorems.hex_78.hex_47.Thm_DirichletTransform_regCarlsonLIntegral_perm


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (σ : Equiv.Perm ι) :
    regCarlsonLContinued t (z ∘ σ) (fun i => hz (σ i)) (b ∘ σ) =
      regCarlsonLContinued t z hz b := by
  apply congrFun (analyticOnNhd_eq_of_eqOn_mvBetaConvergent ?_
    (analyticOnNhd_regCarlsonLContinued t hz) ?_) b
  · intro b _
    exact analyticAt_regCarlsonLContinued_comp (fun i => hz (σ i)) analyticAt_const
      (analyticAt_pi_iff.mpr (fun i =>
        (ContinuousLinearMap.proj (σ i) : (ι → ℂ) →L[ℂ] ℂ).analyticAt b))
  · intro b hb
    calc
      _ = regCarlsonLIntegral t (b ∘ σ) (z ∘ σ) :=
        regCarlsonLContinued_eq_integral t (fun i => hz (σ i)) (fun i => hb (σ i))
      _ = regCarlsonLIntegral t b z := regCarlsonLIntegral_perm t b z σ
      _ = _ := (regCarlsonLContinued_eq_integral t hz hb).symm
end DirichletTransform
