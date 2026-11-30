-- Prove2me | Theorems.hex_00.hex_b2.Thm_DirichletTransform_shiftList_length
-- name    : DirichletTransform.shiftList_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:05.115463+00:00
-- url     : https://prove2.me/theorems/00b26398-acef-481c-9f0f-735ea83913bc
-- title:
--   Dirichlet Transform: shift List length
-- statement:
--   The Dirichlet Transform construction uses the shift List length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L413-L417
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L413-L417

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.shiftList_length (i : ι) (N : ℕ) :
    (shiftList i N).length = (Fintype.card ι - 1) * N := by sorry
