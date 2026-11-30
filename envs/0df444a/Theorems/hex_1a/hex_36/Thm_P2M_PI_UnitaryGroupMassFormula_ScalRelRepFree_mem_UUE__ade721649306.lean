-- Prove2me | Theorems.hex_1a.hex_36.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_UUE__ade721649306
-- name    : P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_UUE__ade721649306
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:21:05.262114+00:00
-- url     : https://prove2.me/theorems/1a36d07e-6e0d-5f03-b9da-88adac3a9867
-- title:
--   P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem UUE  ade721649306: P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem UUE  ade721649306
-- statement:
--   The P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem UUE  ade721649306 construction uses the P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem UUE  ade721649306 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L95-L96

import Mathlib
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Definitions.hex_67.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_IsScalarRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {y y' : LFlag S r T'}
  {n m : S.V ≃ₗ[E] S.V}

theorem P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_UUE__ade721649306 (h : DC Λ F y y' n m) {v : S.V} : v ∈ UUE Λ F y' ↔ n.symm v ∈ UUE Λ F y := by sorry

alias «PI».«UnitaryGroupMassFormula».«ScalRelRepFree».«mem_UUE'» := P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_UUE__ade721649306
