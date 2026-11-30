-- Prove2me | Theorems.hex_0c.hex_97.Thm_ExoticMean_Counterexample_LocalControlData_smallIndicators
-- name    : ExoticMean.Counterexample.LocalControlData.smallIndicators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:49.728055+00:00
-- url     : https://prove2.me/theorems/0c97fcf4-69ed-4bc4-b863-ce7b74c70d2f
-- title:
--   Local Control Data: small Indicators
-- statement:
--   The Local Control Data construction uses the small Indicators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L452-L462
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L452-L462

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

theorem ExoticMean.Counterexample.LocalControlData.smallIndicators
    {m : LinftyPer →L[ℝ] ℝ} (D : LocalControlData m)
    (h1 : m one = 1) (hV : ∀ v ∈ vanishingOnDenseOpen, m v = 0) :
    SmallIndicators D.system := by sorry
