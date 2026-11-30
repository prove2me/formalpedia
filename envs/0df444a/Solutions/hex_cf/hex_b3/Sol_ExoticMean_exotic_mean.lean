-- Prove2me | solution 1 for ExoticMean.exotic_mean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:55.853448+00:00
-- url     : https://prove2.me/submissions/86313596-b35b-442d-8f31-f90a2b45b566

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Theorems.hex_78.hex_c3.Thm_ExoticMean_exists_strong_mean
public import Theorems.hex_8a.hex_b9.Thm_ExoticMean_PeriodicSet_mean_indicator
public import Theorems.hex_28.hex_df.Thm_ExoticMean_PeriodicSet_integral_indicator
public import Theorems.hex_32.hex_18.Thm_ExoticMean_exists_small_periodic_open

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
namespace ExoticMean
theorem _root_.solution :
    ∃ m : LinftyPer →ₗ[ℝ] ℝ,
      (Positive m ∧ m one = 1) ∧
      (∀ (f : LinftyPer) (a : ℝ), m (translate a f) = m f) ∧
      ∃ f : LinftyPer, m f ≠ integral01 f := by
  obtain ⟨m, hm, hpos, h1, hT, hV⟩ := exists_strong_mean
  obtain ⟨O, hOo, hOd, hOμ⟩ := exists_small_periodic_open (1 / 2) (by norm_num)
  refine ⟨m.toLinearMap, ⟨hpos, h1⟩, fun f a => hT a f, O.indicator, ?_⟩
  have hmean := O.mean_indicator m h1 hV hOo hOd
  have hint := O.integral_indicator
  change m O.indicator ≠ integral01 O.indicator
  rw [hmean, hint]
  linarith
end ExoticMean
