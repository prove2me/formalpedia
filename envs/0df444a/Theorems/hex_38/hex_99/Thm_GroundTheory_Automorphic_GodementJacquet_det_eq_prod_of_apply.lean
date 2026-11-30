-- Prove2me | Theorems.hex_38.hex_99.Thm_GroundTheory_Automorphic_GodementJacquet_det_eq_prod_of_apply
-- name    : GroundTheory.Automorphic.GodementJacquet.det_eq_prod_of_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:17:08.608305+00:00
-- url     : https://prove2.me/theorems/38990ab7-e53a-569b-98c5-0db64b56bba5
-- title:
--   Godement Jacquet: det eq prod of apply
-- statement:
--   The Godement Jacquet construction uses the det eq prod of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L19-L27

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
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
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.det_eq_prod_of_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → F) ≃ₗ[F] (ι → F)) (c : ι → F) (h : ∀ x s, L x s = c s * x s) :
    (LinearEquiv.det L : F) = ∏ s, c s := by sorry
