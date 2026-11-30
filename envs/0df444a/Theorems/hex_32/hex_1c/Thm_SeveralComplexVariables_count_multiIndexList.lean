-- Prove2me | Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
-- name    : SeveralComplexVariables.count_multiIndexList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:54.637215+00:00
-- url     : https://prove2.me/theorems/321c7f2b-9acb-4004-975d-66aa9b3cae52
-- title:
--   Several Complex Variables: count multi Index List
-- statement:
--   The Several Complex Variables construction uses the count multi Index List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L49-L52
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L49-L52

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem SeveralComplexVariables.count_multiIndexList (m : Fin d → ℕ) (i : Fin d) :
    (multiIndexList m).count i = m i := by sorry
