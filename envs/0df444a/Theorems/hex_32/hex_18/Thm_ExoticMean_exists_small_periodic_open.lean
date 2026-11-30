-- Prove2me | Theorems.hex_32.hex_18.Thm_ExoticMean_exists_small_periodic_open
-- name    : ExoticMean.exists_small_periodic_open
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:50.168698+00:00
-- url     : https://prove2.me/theorems/321853cf-b771-5006-b123-b9e5abbc90c8
-- title:
--   Exotic Mean: exists small periodic open
-- statement:
--   Outer regularity around a countable dense null set gives a small open
--   dense set on the circle; pulling it back makes it genuinely periodic.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L383-L418
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L383-L418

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

theorem ExoticMean.exists_small_periodic_open (ε : ℝ) (hε : 0 < ε) :
    ∃ O : PeriodicSet, IsOpen O.carrier ∧ Dense O.carrier ∧
      (volume (O.carrier ∩ Ioc (0 : ℝ) 1)).toReal < ε := by sorry
