-- Prove2me | Theorems.hex_1a.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_GoodPointBranch_consZero_apply_zero_f8796c3b106b
-- name    : P2M_GroundTheory_Heights__Heights_GoodPointBranch_consZero_apply_zero_f8796c3b106b
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:28:20.362113+00:00
-- url     : https://prove2.me/theorems/1ae56d15-8595-49ed-956e-e35bd54bacd6
-- title:
--   P2 M Ground Theory Heights  Heights Good Point Branch cons Zero apply zero f8796c3b106b: P2 M Ground Theory Heights  Heights Good Point Branch cons Zero apply zero f8796c3b106b
-- statement:
--   The P2 M Ground Theory Heights  Heights Good Point Branch cons Zero apply zero f8796c3b106b construction uses the P2 M Ground Theory Heights  Heights Good Point Branch cons Zero apply zero f8796c3b106b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/GoodPointBranchSlice.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/GoodPointBranchSlice.lean#L23-L25

import Mathlib
import Definitions.hex_0c.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDivisorGoodPoint
import Definitions.hex_5a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_OsgoodSeparate
import Definitions.hex_2f.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_NormalModelFibreNear
import Definitions.hex_99.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GoodPointBranchSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Filter Topology Matrix ComplexSets Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.GoodPointBranch

theorem P2M_GroundTheory_Heights__Heights_GoodPointBranch_consZero_apply_zero_f8796c3b106b {d : ℕ} (v : Fin d → ℂ) : consZero d v 0 = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«GoodPointBranch».«consZero_apply_zero» := P2M_GroundTheory_Heights__Heights_GoodPointBranch_consZero_apply_zero_f8796c3b106b
