-- Prove2me | Theorems.hex_38.hex_a5.Thm_DirichletTransform_IsCarlsonRSlitContinuation_eqOn
-- name    : DirichletTransform.IsCarlsonRSlitContinuation.eqOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:37:43.734282+00:00
-- url     : https://prove2.me/theorems/38a57a3c-9871-4d82-93ab-e56d233de68b
-- title:
--   Is Carlson RSlit Continuation: eq On
-- statement:
--   The Is Carlson RSlit Continuation construction uses the eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L45-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L45-L49

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsCarlsonRSlitContinuation.eqOn {t : ℂ} {b : ι → ℂ} {F G : (ι → ℂ) → ℂ}
    (hF : IsCarlsonRSlitContinuation t b F) (hG : IsCarlsonRSlitContinuation t b G) :
    Set.EqOn F G carlsonRSlitDomain := by sorry
