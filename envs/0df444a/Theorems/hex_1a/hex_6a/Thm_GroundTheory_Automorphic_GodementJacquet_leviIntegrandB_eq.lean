-- Prove2me | Theorems.hex_1a.hex_6a.Thm_GroundTheory_Automorphic_GodementJacquet_leviIntegrandB_eq
-- name    : GroundTheory.Automorphic.GodementJacquet.leviIntegrandB_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:36:31.857214+00:00
-- url     : https://prove2.me/theorems/1a6aeace-a981-5644-bed5-5af2672f04f5
-- title:
--   Godement Jacquet: levi Integrand B eq
-- statement:
--   The Godement Jacquet construction uses the levi Integrand B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedParabolic.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedParabolic.lean#L106-L113

import Mathlib
import Definitions.hex_68.hex_1d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedTensor
import Definitions.hex_49.hex_88.Def_GroundTheory_AutomorphicForms_InductionParabolicLocal
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}

theorem GroundTheory.Automorphic.GodementJacquet.leviIntegrandB_eq (Ψ : Matrix (Fin n) (Fin n) F → ℂ) (w : W) (ℓ : Module.Dual ℂ W)
    (s : ℂ) (m : levi F n β) :
    Ψ ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
        (((leviRatio β m * leviSqrtModular β m : ℝ≥0) : ℂ) *
          detPow (m : GL (Fin n) F) (1 - s + ((n : ℂ) - 1) / 2)) * ℓ (σ m⁻¹ w) =
      leviIntegrandB σ (inducedChar β) Ψ w ℓ s m := by sorry
