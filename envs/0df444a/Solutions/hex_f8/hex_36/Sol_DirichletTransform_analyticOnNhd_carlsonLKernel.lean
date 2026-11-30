-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonLKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:35:08.006376+00:00
-- url     : https://prove2.me/submissions/ece6b111-2c24-4574-aee5-bd195cf0571e

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) :
    AnalyticOnNhd ℂ (carlsonLKernel t) slitPlane := by
  intro w hw
  have hp : AnalyticAt ℂ (fun v : ℂ => v ^ t) w := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem hw] with v hv
    exact differentiableAt_id.cpow_const hv
  exact hp.mul (analyticAt_clog hw)
end DirichletTransform
