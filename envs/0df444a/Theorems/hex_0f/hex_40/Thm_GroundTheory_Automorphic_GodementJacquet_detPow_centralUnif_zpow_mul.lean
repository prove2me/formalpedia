-- Prove2me | Theorems.hex_0f.hex_40.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_centralUnif_zpow_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.detPow_centralUnif_zpow_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:14:21.471443+00:00
-- url     : https://prove2.me/theorems/0f409014-e619-4384-9262-6ea0a178a69f
-- title:
--   Godement Jacquet: det Pow central Unif zpow mul
-- statement:
--   The Godement Jacquet construction uses the det Pow central Unif zpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L47-L50

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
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
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.detPow_centralUnif_zpow_mul (j : ℤ) (g : GL (Fin m) F) (s : ℂ) :
    detPow (centralUnif F m ^ j * g) s = qs F s ^ (j * (m : ℤ)) * detPow g s := by sorry
