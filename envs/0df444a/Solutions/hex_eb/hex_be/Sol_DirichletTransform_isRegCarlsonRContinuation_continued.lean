-- Prove2me | solution 1 for DirichletTransform.isRegCarlsonRContinuation_continued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:11:28.034439+00:00
-- url     : https://prove2.me/submissions/86f8ccff-879f-4867-823f-6b025c9e0fa1

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    IsRegCarlsonRContinuation t z (regCarlsonRContinued t z hz) :=
  (exists_isRegCarlsonRContinuation t hz).choose_spec
end DirichletTransform
