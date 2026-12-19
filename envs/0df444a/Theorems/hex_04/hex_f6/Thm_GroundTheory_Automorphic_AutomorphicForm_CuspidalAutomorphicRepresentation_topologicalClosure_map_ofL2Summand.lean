-- Prove2me | Theorems.hex_04.hex_f6.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_topologicalClosure_map_ofL2Summand
-- name    : GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.topologicalClosure_map_ofL2Summand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:41:30.368264+00:00
-- url     : https://prove2.me/theorems/04f62f3a-05aa-58f3-aaa3-ac1e247cd184
-- title:
--   Cuspidal Automorphic Representation: topological Closure map of L2 Summand
-- statement:
--   The Cuspidal Automorphic Representation construction uses the topological Closure map of L2 Summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents.lean#L29-L32

import Mathlib
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
open CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable {μ : Measure (Reduction.normOneGL K n)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.topologicalClosure_map_ofL2Summand (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible) :
    ((ofL2Summand V hV hirr).carrier.map (cuspVecL μ)).topologicalClosure = V := by sorry
