-- Prove2me | solution 1 for Auto.aux_uniPairTrig.u_iteratedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:43:12.107574+00:00
-- url     : https://prove2.me/submissions/6c03cb80-11c2-4398-930a-072d37d4bc02

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution {H : ℝ → ℝ} (q : ℕ) (hq : 0 < q) (x : ℝ) :
    iteratedDeriv q (u H) x = -(Real.pi / 2) * iteratedDeriv q H x := by
  unfold u
  rw [iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_const_sub hq]
  simp only [iteratedDeriv_neg]
  ring
end Auto.aux_uniPairTrig
