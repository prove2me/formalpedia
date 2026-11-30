-- Prove2me | Theorems.hex_43.hex_f2.Thm_DirichletTransform_TwoVariable_tendsto_regRIntegral_confluent
-- name    : DirichletTransform.TwoVariable.tendsto_regRIntegral_confluent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:39.709291+00:00
-- url     : https://prove2.me/theorems/43f28464-5299-5cce-8db9-e41d83396667
-- title:
--   Two Variable: tendsto reg RIntegral confluent
-- statement:
--   The natural-power two-variable R-integrals coalesce to the two-variable S-integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean#L45-L51
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean#L45-L51

module
public import Definitions.hex_e8.hex_e3.Def_Carlson_TwoVariable_S_Basic
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
public import Definitions.hex_05.hex_a9.Def_Carlson_TwoVariable_S
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.tendsto_regRIntegral_confluent (b₀ b₁ z₀ z₁ : ℂ)
    (hb : pair b₀ b₁ ∈ mvBetaConvergent) :
    Tendsto (fun n : ℕ ↦ regRIntegral n b₀ b₁ (1 + z₀ / n) (1 + z₁ / n)) atTop
      (𝓝 (regSIntegral b₀ b₁ z₀ z₁)) := by sorry
