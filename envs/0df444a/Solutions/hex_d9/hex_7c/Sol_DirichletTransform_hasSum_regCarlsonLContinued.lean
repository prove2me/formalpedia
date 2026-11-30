-- Prove2me | solution 1 for DirichletTransform.hasSum_regCarlsonLContinued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:12:20.23141+00:00
-- url     : https://prove2.me/submissions/ebedc1a4-15c4-42e7-95ff-4097972742db

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_10.hex_89.Def_Carlson_L_Series
public import Theorems.hex_0d.hex_aa.Thm_DirichletTransform_ball_one_subset_slitPlane
public import Theorems.hex_23.hex_11.Thm_DirichletTransform_IsRegCarlsonContinuation_hasSum_taylor
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_52.hex_f4.Thm_DirichletTransform_isRegCarlsonLContinuation_continued


set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    (hz1 : ‖fun i => z i - 1‖ < 1) :
    HasSum (fun n => carlsonLCoeff n t * regCarlsonR n (fun i => z i - 1) b)
      (regCarlsonLContinued t z hz b) :=
  (isRegCarlsonLContinuation_continued t hz).hasSum_taylor
    ((analyticOnNhd_carlsonLKernel t).mono ball_one_subset_slitPlane) hz1 b
end DirichletTransform
