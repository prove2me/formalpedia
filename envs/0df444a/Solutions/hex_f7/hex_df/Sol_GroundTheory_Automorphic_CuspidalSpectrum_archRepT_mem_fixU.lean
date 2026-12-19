-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archRepT_mem_fixU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:43:22.821559+00:00
-- url     : https://prove2.me/submissions/b4204683-e8b7-4204-89a2-db53d6f76e98

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Theorems.hex_3c.hex_f9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finOne_archP_comm
import Theorems.hex_61.hex_87.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archRepT_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {U : Subgroup (AdelicGLn.integralFiniteGL K n)} (a : archGroup K n)
    {y : CuspL2 μ} (hy : y ∈ fixU μ U) : archRepT μ a y ∈ fixU μ U := by
  intro u hu
  rw [archRepT_apply, ← UnitaryRep.map_mul_apply, finOne_archP_comm, UnitaryRep.map_mul_apply, hy u hu]
end GroundTheory.Automorphic.CuspidalSpectrum
