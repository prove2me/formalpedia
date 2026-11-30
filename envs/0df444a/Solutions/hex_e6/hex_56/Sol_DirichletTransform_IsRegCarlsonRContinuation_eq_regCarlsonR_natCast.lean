-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonRContinuation.eq_regCarlsonR_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:43:37.591435+00:00
-- url     : https://prove2.me/submissions/86af69cf-2f7c-44e9-8cc4-dfd9d38f2386

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Theorems.hex_66.hex_3b.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq
public import Theorems.hex_bf.hex_05.Thm_DirichletTransform_isRegCarlsonRContinuation_natCast
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonRContinuation
theorem _root_.solution
    {n : ℕ} {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonRContinuation (n : ℂ) z G) :
    G = regCarlsonR n z :=
  hG.eq (isRegCarlsonRContinuation_natCast n z)
end IsRegCarlsonRContinuation
end DirichletTransform
