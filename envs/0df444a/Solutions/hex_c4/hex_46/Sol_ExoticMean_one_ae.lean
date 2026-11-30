-- Prove2me | solution 1 for ExoticMean.one_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:01:48.019388+00:00
-- url     : https://prove2.me/submissions/eaa1b32b-9747-4710-8a04-ffacbb229a11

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
theorem _root_.solution : ⇑one.val =ᵐ[volume] fun _ => (1 : ℝ) := linftyConst_ae volume 1
end ExoticMean
