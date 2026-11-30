-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonRSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:07:41.21549+00:00
-- url     : https://prove2.me/submissions/cad6190d-bc75-4353-9dff-5d429f874343

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit

set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ) :
    AnalyticOnNhd ℂ (carlsonRSlit t b) carlsonRSlitDomain :=
  fun z hz => analyticAt_const.mul (analyticOnNhd_regCarlsonRSlit t b z hz)
end DirichletTransform
