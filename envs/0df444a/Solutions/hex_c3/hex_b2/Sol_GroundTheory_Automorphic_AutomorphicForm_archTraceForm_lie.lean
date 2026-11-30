-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.archTraceForm_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:01:37.745929+00:00
-- url     : https://prove2.me/submissions/58f7760a-c756-492d-997d-7fe2d48ff4f1

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_81.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_archTraceForm_apply
import Theorems.hex_0f.hex_16.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_coe_bracket
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (X Y Z : (isExpLieAlgebra K n).lieSubalgebra) :
    archTraceForm K n ⁅X, Y⁆ Z = -archTraceForm K n Y ⁅X, Z⁆ := by
  rw [archTraceForm_apply, archTraceForm_apply, mat_coe_bracket, mat_coe_bracket]
  set x := mat (X : ArchMatrix K n)
  set y := mat (Y : ArchMatrix K n)
  set z := mat (Z : ArchMatrix K n)
  have e : trace (y * (z * x)) = trace (x * y * z) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, e, Matrix.mul_assoc y x z,
    map_sub, map_sub]
  ring
end GroundTheory.Automorphic.AutomorphicForm
