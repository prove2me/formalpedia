-- Prove2me | solution 1 for DirichletTransform.analyticAt_regCarlsonRSlit_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:49:51.625134+00:00
-- url     : https://prove2.me/submissions/29dbb81b-c6fa-4eb8-8f24-0cd18c7b320a

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Theorems.hex_6c.hex_58.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit_joint

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) :
    AnalyticAt ℂ (fun q => regCarlsonRSlit (t q) (b q) (z q)) p := by
  let f : E → Option (ι ⊕ ι) → ℂ := fun q k =>
    k.elim (t q) (Sum.elim (b q) (z q))
  have hf : AnalyticAt ℂ f p := by
    apply analyticAt_pi_iff.mpr
    intro k
    cases k with
    | none => exact ht
    | some k =>
      cases k with
      | inl i => exact (analyticAt_pi_iff.mp hb) i
      | inr i => exact (analyticAt_pi_iff.mp hz) i
  exact (analyticOnNhd_regCarlsonRSlit_joint (f p) hslit).comp_of_eq hf rfl
end DirichletTransform
