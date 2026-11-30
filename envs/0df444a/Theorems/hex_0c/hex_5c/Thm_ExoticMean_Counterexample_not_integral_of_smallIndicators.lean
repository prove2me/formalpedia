-- Prove2me | Theorems.hex_0c.hex_5c.Thm_ExoticMean_Counterexample_not_integral_of_smallIndicators
-- name    : ExoticMean.Counterexample.not_integral_of_smallIndicators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:23.516129+00:00
-- url     : https://prove2.me/theorems/0c5c8dde-c710-510d-84ed-4639586fe2c6
-- title:
--   Counterexample: not integral of small Indicators
-- statement:
--   The Counterexample construction uses the not integral of small Indicators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L403-L419
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L403-L419

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization

theorem ExoticMean.Counterexample.not_integral_of_smallIndicators (S : ScalarSystem)
    (hT : ∀ t, S.T t = ContinuousLinearMap.id ℝ ℝ)
    (hsmall : SmallIndicators S) : ¬ HasIntegralRepresentation S := by sorry
