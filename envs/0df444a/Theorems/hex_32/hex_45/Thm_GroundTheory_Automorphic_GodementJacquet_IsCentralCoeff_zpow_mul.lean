-- Prove2me | Theorems.hex_32.hex_45.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_zpow_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.zpow_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:22:40.828444+00:00
-- url     : https://prove2.me/theorems/32459d34-66fd-52e8-8814-bdfd8ccc28f0
-- title:
--   Is Central Coeff: zpow mul
-- statement:
--   The Is Central Coeff construction uses the zpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L138-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L138-L149

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
open GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff
variable {α : ℂ} {c : GL (Fin m) F → ℂ}

theorem GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.zpow_mul (hc : IsCentralCoeff m α c) (j : ℤ) (g : GL (Fin m) F) :
    c (centralUnif F m ^ j * g) = α ^ j * c g := by sorry
