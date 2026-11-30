-- Prove2me | Theorems.hex_3f.hex_3a.Thm_ExoticMean_Counterexample_ae_on_cell
-- name    : ExoticMean.Counterexample.ae_on_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:01.638307+00:00
-- url     : https://prove2.me/theorems/3f3a912a-bfe9-506f-851a-e75b0f41ec8c
-- title:
--   Counterexample: ae on cell
-- statement:
--   The Counterexample construction uses the ae on cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L69-L73
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L69-L73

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

theorem ExoticMean.Counterexample.ae_on_cell {p : ℝ → Prop} (hp : ∀ᵐ r ∂muPlus, p r) :
    ∀ᵐ r ∂volume.restrict cell, p r := by sorry
