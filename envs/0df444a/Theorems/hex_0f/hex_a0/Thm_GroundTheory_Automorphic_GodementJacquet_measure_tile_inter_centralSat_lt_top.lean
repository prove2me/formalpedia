-- Prove2me | Theorems.hex_0f.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_measure_tile_inter_centralSat_lt_top
-- name    : GroundTheory.Automorphic.GodementJacquet.measure_tile_inter_centralSat_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:20:18.360525+00:00
-- url     : https://prove2.me/theorems/0fa0faae-68db-5b7c-828c-6bb770867f5b
-- title:
--   Godement Jacquet: measure tile inter central Sat lt top
-- statement:
--   The Godement Jacquet construction uses the measure tile inter central Sat lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L69-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L69-L95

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

theorem GroundTheory.Automorphic.GodementJacquet.measure_tile_inter_centralSat_lt_top [NeZero m] (μ : Measure (GL (Fin m) F))
    [μ.IsHaarMeasure] {C : Set (GL (Fin m) F)} (hC : IsCompact C) :
    μ (tile F m 0 ∩ centralSat m C) < ⊤ := by sorry
