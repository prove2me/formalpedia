-- Prove2me | Theorems.hex_2a.hex_12.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_centralSat
-- name    : GroundTheory.Automorphic.GodementJacquet.measurableSet_centralSat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:20:10.870476+00:00
-- url     : https://prove2.me/theorems/2a12da8c-99cd-5d39-b13e-0d5143cfcb40
-- title:
--   Godement Jacquet: measurable Set central Sat
-- statement:
--   The Godement Jacquet construction uses the measurable Set central Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L61-L67

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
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
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]

theorem GroundTheory.Automorphic.GodementJacquet.measurableSet_centralSat {C : Set (GL (Fin m) F)} (hC : IsCompact C) :
    MeasurableSet (centralSat m C) := by sorry
