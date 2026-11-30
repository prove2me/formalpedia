-- Prove2me | Theorems.hex_30.hex_fc.Thm_GroundTheory_Automorphic_GodementJacquet_coe_centralUnif_zpow
-- name    : GroundTheory.Automorphic.GodementJacquet.coe_centralUnif_zpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:51.74773+00:00
-- url     : https://prove2.me/theorems/30fcb698-d5ae-5d4a-b12d-468fd71b2b8c
-- title:
--   Godement Jacquet: coe central Unif zpow
-- statement:
--   The Godement Jacquet construction uses the coe central Unif zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L210-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L210-L225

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

theorem GroundTheory.Automorphic.GodementJacquet.coe_centralUnif_zpow (j : ℤ) :
    ((centralUnif F m ^ j : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) =
      ((uniformizer F : F) ^ j) • (1 : Matrix (Fin m) (Fin m) F) := by sorry
