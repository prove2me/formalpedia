-- Prove2me | Theorems.hex_01.hex_0f.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm___centralZ_eq_zero_e7a4279b10fe
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm___centralZ_eq_zero_e7a4279b10fe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:44:10.740706+00:00
-- url     : https://prove2.me/theorems/010f12db-bef4-5df4-8bcf-9954b0f2033d
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form   central Z eq zero e7a4279b10fe: P2 M Ground Theory Automorphic Automorphic Form   central Z eq zero e7a4279b10fe
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form   central Z eq zero e7a4279b10fe construction uses the P2 M Ground Theory Automorphic Automorphic Form   central Z eq zero e7a4279b10fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L61-L74

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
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
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem P2M_GroundTheory_Automorphic_AutomorphicForm___centralZ_eq_zero_e7a4279b10fe {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n) :
    (gkModuleCusp K n).ρ (centralZ K n) φ = 0 := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«ρ_centralZ_eq_zero» := P2M_GroundTheory_Automorphic_AutomorphicForm___centralZ_eq_zero_e7a4279b10fe
