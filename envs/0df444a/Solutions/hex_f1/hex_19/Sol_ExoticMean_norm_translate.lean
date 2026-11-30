-- Prove2me | solution 1 for ExoticMean.norm_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:24.250919+00:00
-- url     : https://prove2.me/submissions/3f7685ce-bbf8-4ec9-ac35-568127baccda

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Theorems.hex_9d.hex_32.Thm_ExoticMean_norm_shift

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
namespace ExoticMean
theorem _root_.solution (a : ℝ) (f : LinftyPer) : ‖translate a f‖ = ‖f‖ :=
  norm_shift a f.val
end ExoticMean
