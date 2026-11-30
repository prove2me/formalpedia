-- Prove2me | Theorems.hex_0d.hex_fd.Thm_GroundTheory_Automorphic_GodementJacquet_matrixMeasure_det_eq_zero
-- name    : GroundTheory.Automorphic.GodementJacquet.matrixMeasure_det_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:08:26.944162+00:00
-- url     : https://prove2.me/theorems/0dfdb425-98ad-52b1-9ad9-30d1f9f1ecfb
-- title:
--   Godement Jacquet: matrix Measure det eq zero
-- statement:
--   The Godement Jacquet construction uses the matrix Measure det eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L193-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L193-L234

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
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.matrixMeasure_det_eq_zero (μ₁ : Measure F) [μ₁.IsAddHaarMeasure] :
    matrixMeasure (n := Fin m) μ₁ {X : Matrix (Fin m) (Fin m) F | X.det = 0} = 0 := by sorry
