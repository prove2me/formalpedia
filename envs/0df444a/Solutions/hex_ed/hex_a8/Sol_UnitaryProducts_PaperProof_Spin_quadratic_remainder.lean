-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.quadratic_remainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:28:19.184455+00:00
-- url     : https://prove2.me/submissions/122a395c-b0f3-4552-ac52-59849e134dde

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Theorems.hex_64.hex_b7.Thm_UnitaryProducts_PaperProof_Spin_derivative_power_remainder
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) (hd0 : deriv f 0 = 0) :
    (fun x : ℝ ↦ f x - f 0) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ 2) := by
  have hc : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by norm_num)
  have hd := hc.differentiableAt (by norm_num)
  have hb := hd.hasDerivAt.isBigO_sub
  simp only [hd0, sub_zero] at hb
  apply derivative_power_remainder 1 ?_ (by simpa only [pow_one] using hb)
  filter_upwards [hf.eventually (by norm_num)] with x hx
  exact hx.differentiableAt (by norm_num)
end UnitaryProducts.PaperProof.Spin
