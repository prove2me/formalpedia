-- Prove2me | Theorems.hex_29.hex_56.Thm_DirichletTransform_analyticAt_carlsonPartialDeriv_regCarlsonLSlit_comp
-- name    : DirichletTransform.analyticAt_carlsonPartialDeriv_regCarlsonLSlit_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:27:52.396016+00:00
-- url     : https://prove2.me/theorems/295679dd-e96b-528c-918b-e84db7e3b1ee
-- title:
--   Dirichlet Transform: analytic At carlson Partial Deriv reg Carlson LSlit comp
-- statement:
--   The Dirichlet Transform construction uses the analytic At carlson Partial Deriv reg Carlson LSlit comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L47-L63
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L47-L63

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticAt_carlsonPartialDeriv_regCarlsonLSlit_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) (i : ι) :
    AnalyticAt ℂ (fun q => carlsonPartialDeriv i (regCarlsonLSlit (t q) (b q)) (z q)) p := by sorry
