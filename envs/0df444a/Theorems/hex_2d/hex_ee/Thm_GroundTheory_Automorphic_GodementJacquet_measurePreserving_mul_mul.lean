-- Prove2me | Theorems.hex_2d.hex_ee.Thm_GroundTheory_Automorphic_GodementJacquet_measurePreserving_mul_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.measurePreserving_mul_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:11:49.370768+00:00
-- url     : https://prove2.me/theorems/2deefa5e-e0db-5d01-a44d-46500fef38c4
-- title:
--   Godement Jacquet: measure Preserving mul mul
-- statement:
--   The Godement Jacquet construction uses the measure Preserving mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L66-L81

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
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
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.measurePreserving_mul_mul (μF : Measure F) [μF.IsAddHaarMeasure] {a b : GL (Fin n) F}
    (ha : a ∈ integralGL F n) (hb : b ∈ integralGL F n) :
    MeasurePreserving (fun X : Matrix (Fin n) (Fin n) F =>
      (a : Matrix (Fin n) (Fin n) F) * X * (b : Matrix (Fin n) (Fin n) F))
      (matrixMeasure μF) (matrixMeasure μF) := by sorry
