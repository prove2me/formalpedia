-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.measurableSet_levelDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:44:47.286949+00:00
-- url     : https://prove2.me/submissions/8d0f4d65-cb9a-44e4-991e-b4585e89f017

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Theorems.hex_72.hex_84.Thm_GroundTheory_Automorphic_GL2Classical_measurableSet_levelIdeal
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : MeasurableSet (levelDomain N) :=
  (measurableSet_Ico.preimage realHomeomorph.continuous.measurable).prod (measurableSet_levelIdeal N)
end GroundTheory.Automorphic.GL2Classical
