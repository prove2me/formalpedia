-- Prove2me | Theorems.hex_45.hex_99.Thm_GroundTheory_Automorphic_GodementJacquet_inducedFE_of_leviFE
-- name    : GroundTheory.Automorphic.GodementJacquet.inducedFE_of_leviFE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:52.762303+00:00
-- url     : https://prove2.me/theorems/4599006d-1bbb-5c17-9a47-75bcb077002f
-- title:
--   Godement Jacquet: induced FE of levi FE
-- statement:
--   The Godement Jacquet construction uses the induced FE of levi FE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInduced.lean#L110-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInduced.lean#L110-L262

import Mathlib
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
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

theorem GroundTheory.Automorphic.GodementJacquet.inducedFE_of_leviFE [mG : MeasurableSpace (GL (Fin n) F)] [hGB : BorelSpace (GL (Fin n) F)]
    (μG : Measure (GL (Fin n) F)) [μG.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {γ : RatFunc ℂ} (hL : LeviFE F σ (inducedChar β) (leviMeasure β ψ) ψ γ) :
    InducedFE F σ μG ψ γ := by sorry
