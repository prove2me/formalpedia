-- Prove2me | Theorems.hex_05.hex_0e.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_zeroBlock_apply
-- name    : GroundTheory.Automorphic.GodementJacquet.continuous_zeroBlock_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:51:49.948694+00:00
-- url     : https://prove2.me/theorems/050e8d7b-7136-51e2-b8a9-a67e85712fa0
-- title:
--   Godement Jacquet: continuous zero Block apply
-- statement:
--   The Godement Jacquet construction uses the continuous zero Block apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZeta.lean#L349-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZeta.lean#L349-L355

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]

theorem GroundTheory.Automorphic.GodementJacquet.continuous_zeroBlock_apply (b : Set.range β) (i j : Fin n) :
    Continuous fun m : levi F n β =>
      zeroBlock b ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j := by sorry
