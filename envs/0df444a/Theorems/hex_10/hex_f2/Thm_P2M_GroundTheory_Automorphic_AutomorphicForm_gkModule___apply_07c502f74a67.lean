-- Prove2me | Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:45:47.656891+00:00
-- url     : https://prove2.me/theorems/10f23c00-a0d3-4fea-a6bd-86edb1a3f3aa
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form gk Module   apply 07c502f74a67: P2 M Ground Theory Automorphic Automorphic Form gk Module   apply 07c502f74a67
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form gk Module   apply 07c502f74a67 construction uses the P2 M Ground Theory Automorphic Automorphic Form gk Module   apply 07c502f74a67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L283-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L283-L284

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5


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

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67 (k : archCompact K n) (v : smoothKZ K n) :
    (gkModule K n).σ k v = archCompactRepKZ K n k v := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«gkModule_σ_apply» := P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67

attribute [defeq] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
