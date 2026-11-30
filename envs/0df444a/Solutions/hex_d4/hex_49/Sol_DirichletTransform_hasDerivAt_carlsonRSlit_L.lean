-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_carlsonRSlit_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:46:31.272896+00:00
-- url     : https://prove2.me/submissions/303f7bda-8936-4ddf-9bde-c073a7bb5e6e

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_72.hex_17.Thm_DirichletTransform_hasDerivAt_regCarlsonRSlit_L

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    HasDerivAt (fun s => carlsonRSlit s b z) (carlsonLSlit t b z) t :=
  (hasDerivAt_regCarlsonRSlit_L t b hz).const_mul (Gamma (∑ i, b i))
end DirichletTransform
