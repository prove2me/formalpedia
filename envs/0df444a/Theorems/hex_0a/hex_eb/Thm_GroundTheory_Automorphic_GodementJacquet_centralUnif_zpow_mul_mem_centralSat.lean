-- Prove2me | Theorems.hex_0a.hex_eb.Thm_GroundTheory_Automorphic_GodementJacquet_centralUnif_zpow_mul_mem_centralSat
-- name    : GroundTheory.Automorphic.GodementJacquet.centralUnif_zpow_mul_mem_centralSat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:20:11.411043+00:00
-- url     : https://prove2.me/theorems/0aeb568e-3363-56ce-9e90-1bb2f1af8207
-- title:
--   Godement Jacquet: central Unif zpow mul mem central Sat
-- statement:
--   The Godement Jacquet construction uses the central Unif zpow mul mem central Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L43-L49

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

theorem GroundTheory.Automorphic.GodementJacquet.centralUnif_zpow_mul_mem_centralSat {C : Set (GL (Fin m) F)} (j : ℤ) (g : GL (Fin m) F) :
    centralUnif F m ^ j * g ∈ centralSat m C ↔ g ∈ centralSat m C := by sorry
