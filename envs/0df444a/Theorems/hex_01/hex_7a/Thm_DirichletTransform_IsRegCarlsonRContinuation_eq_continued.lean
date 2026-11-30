-- Prove2me | Theorems.hex_01.hex_7a.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq_continued
-- name    : DirichletTransform.IsRegCarlsonRContinuation.eq_continued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:01.563296+00:00
-- url     : https://prove2.me/theorems/017a5520-324a-5989-9640-db37c05e5295
-- title:
--   Is Reg Carlson RContinuation: eq continued
-- statement:
--   Any entire continuation agrees with the selected regularized R-function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L104-L108
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L104-L108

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

theorem DirichletTransform.IsRegCarlsonRContinuation.eq_continued {t : ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonRContinuation t z G)
    (hz : z ∈ carlsonRVariableDomain) :
    G = regCarlsonRContinued t z hz := by sorry
