-- Prove2me | solution 1 for DirichletTransform.regCarlsonRContinued_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:50:38.422982+00:00
-- url     : https://prove2.me/submissions/0821e82f-4dbd-44f2-96fb-1d87dc007ae9

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Theorems.hex_eb.hex_be.Thm_DirichletTransform_isRegCarlsonRContinuation_continued
public import Theorems.hex_e6.hex_56.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq_regCarlsonR_natCast

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued (n : ℂ) z hz = regCarlsonR n z :=
  (isRegCarlsonRContinuation_continued (n : ℂ) hz).eq_regCarlsonR_natCast
end DirichletTransform
