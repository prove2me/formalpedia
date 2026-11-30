-- Prove2me | solution 1 for DirichletTransform.regCarlsonRContinued_aggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:37:51.261296+00:00
-- url     : https://prove2.me/submissions/833a43e4-2c27-472f-9c07-aabd969f4be2

module
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_9b.hex_b2.Thm_DirichletTransform_IsRegCarlsonContinuation_aggregate
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_eb.hex_be.Thm_DirichletTransform_isRegCarlsonRContinuation_continued


set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution {q : ι → κ} (hq : Function.Surjective q)
    (t : ℂ) {z : κ → ℂ} (hz : z ∈ carlsonRVariableDomain) (b : ι → ℂ) :
    regCarlsonRContinued t (z ∘ q) (fun i => hz (q i)) b =
      regCarlsonRContinued t z hz (stdSimplexAggregate q b) := by
  exact IsRegCarlsonContinuation.aggregate hq
    (isRegCarlsonRContinuation_continued t (fun i => hz (q i)))
    (isRegCarlsonRContinuation_continued t hz)
    ((continuous_carlsonAffineForm z).continuousOn.cpow_const
      (fun _ hu => carlsonAffineForm_mem_slitPlane hz hu)) b
end DirichletTransform
