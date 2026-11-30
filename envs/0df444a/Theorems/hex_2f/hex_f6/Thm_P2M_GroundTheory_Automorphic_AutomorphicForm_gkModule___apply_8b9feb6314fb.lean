-- Prove2me | Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:45:55.918138+00:00
-- url     : https://prove2.me/theorems/2ff67c86-726e-4b89-869b-d9aedc51ec06
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form gk Module   apply 8b9feb6314fb: P2 M Ground Theory Automorphic Automorphic Form gk Module   apply 8b9feb6314fb
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form gk Module   apply 8b9feb6314fb construction uses the P2 M Ground Theory Automorphic Automorphic Form gk Module   apply 8b9feb6314fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L280-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L280-L281

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe


set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
attribute [local instance 100] LieRing.ofAssociativeRing

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb (X : (isExpLieAlgebra K n).lieSubalgebra) (v : smoothKZ K n) :
    (gkModule K n).ρ X v = uActionKZ K n (UniversalEnvelopingAlgebra.ι ℝ X) v := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«gkModule_ρ_apply» := P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb

attribute [defeq] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
