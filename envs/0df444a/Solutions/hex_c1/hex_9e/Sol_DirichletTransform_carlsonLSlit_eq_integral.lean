-- Prove2me | solution 1 for DirichletTransform.carlsonLSlit_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:45:34.532529+00:00
-- url     : https://prove2.me/submissions/696d3e65-b888-4536-bc8f-a2241a04305d

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_b1.hex_92.Thm_DirichletTransform_carlsonLSlit_eq_continued
public import Theorems.hex_61.hex_87.Thm_DirichletTransform_carlsonLContinued_eq_integral


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hb : b ∈ mvBetaConvergent) :
    carlsonLSlit t b z = carlsonLIntegral t b z := by
  rw [carlsonLSlit_eq_continued t b hz, carlsonLContinued_eq_integral t hz hb]
end DirichletTransform
