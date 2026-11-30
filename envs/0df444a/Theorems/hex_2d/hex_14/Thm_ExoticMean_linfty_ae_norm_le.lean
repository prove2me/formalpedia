-- Prove2me | Theorems.hex_2d.hex_14.Thm_ExoticMean_linfty_ae_norm_le
-- name    : ExoticMean.linfty_ae_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:30.505304+00:00
-- url     : https://prove2.me/theorems/2d144185-56d5-5ef9-97be-06db760bc575
-- title:
--   Exotic Mean: linfty ae norm le
-- statement:
--   The Exotic Mean construction uses the linfty ae norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L62-L71
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L62-L71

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

theorem ExoticMean.linfty_ae_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by sorry
