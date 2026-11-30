-- Prove2me | Theorems.hex_28.hex_df.Thm_ExoticMean_PeriodicSet_integral_indicator
-- name    : ExoticMean.PeriodicSet.integral_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:46.796571+00:00
-- url     : https://prove2.me/theorems/28dfff82-d9ac-583c-be72-9013040554ea
-- title:
--   Periodic Set: integral indicator
-- statement:
--   The Periodic Set construction uses the integral indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L360-L365
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L360-L365

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
open ExoticMean.PeriodicSet

theorem ExoticMean.PeriodicSet.integral_indicator (O : PeriodicSet) :
    integral01 O.indicator = (volume (O.carrier ∩ Ioc (0 : ℝ) 1)).toReal := by sorry
