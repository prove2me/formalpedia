-- Prove2me | solution 1 for ExoticMean.translate_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:32.535952+00:00
-- url     : https://prove2.me/submissions/ce566f30-90a4-48b1-8928-c46c6c37a28a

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
namespace ExoticMean
theorem _root_.solution (a : ℝ) (f : LinftyPer) :
    ⇑((translate a f).val) =ᵐ[volume] fun r => f.val (r - a) := by
  simpa [translate, sub_eq_add_neg, add_comm] using shift_ae a f.val
end ExoticMean
