-- Prove2me | Theorems.hex_35.hex_a6.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_blockOrds
-- name    : GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_blockOrds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:02.171129+00:00
-- url     : https://prove2.me/theorems/35a67046-25e2-5ac2-b4bd-ee740951f5a9
-- title:
--   Godement Jacquet: is Locally Constant block Ords
-- statement:
--   The Godement Jacquet construction uses the is Locally Constant block Ords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L110-L114

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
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
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]

theorem GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_blockOrds :
    IsLocallyConstant fun m : levi F n β => fun b : Set.range β => blockOrd F b m := by sorry
