-- Prove2me | solution 1 for UnitaryProducts.Paper.frameLip_eq_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:35.020873+00:00
-- url     : https://prove2.me/submissions/851b2f8a-9e51-4ce4-96e6-f1a96a615f93

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
public import Theorems.hex_b2.hex_22.Thm_UnitaryProducts_Corrector_hasDerivAt_frameMult
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts
namespace UnitaryProducts.Paper
theorem _root_.solution {x : ℝ} (hx0 : 0 < x) (hx : x < 2 * π) :
    frameLip x = -2/x^3+Real.cot (x/2)/(2*x^2)+1/(4*x*Real.sin (x/2)^2) := by
  have ha : |x| < 2 * π := by rwa [abs_of_pos hx0]
  have hsx : 0 < Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- The closed form agrees with `frameMult` near `x`.
  have hev : (fun y ↦ 1/y^2 - Real.cos (y/2)/(2*y*Real.sin (y/2))) =ᶠ[𝓝 x] frameMult := by
    filter_upwards [lt_mem_nhds hx0] with y hy
    rw [frameMult, if_neg hy.ne', Real.cot_eq_cos_div_sin]
    field_simp
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (y/2)) (Real.cos (x/2) * (1/2)) x :=
    ((hasDerivAt_id' x).div_const 2).sin
  have hc : HasDerivAt (fun y : ℝ ↦ Real.cos (y/2)) (-Real.sin (x/2) * (1/2)) x :=
    ((hasDerivAt_id' x).div_const 2).cos
  have hden : HasDerivAt (fun y : ℝ ↦ 2*y*Real.sin (y/2))
      (2*1*Real.sin (x/2) + 2*x*(Real.cos (x/2) * (1/2))) x :=
    ((hasDerivAt_id' x).const_mul 2).mul hs
  have hq : HasDerivAt (fun y : ℝ ↦ 1/y^2) (-(2*x)/(x^2)^2) x := by
    refine (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ one_div (y ^ 2))).congr_deriv ?_
    simp
  have hne : 2*x*Real.sin (x/2) ≠ 0 := by positivity
  have hf := (hq.sub (hc.div hden hne)).congr_of_eventuallyEq hev.symm
  rw [(hasDerivAt_frameMult ha).unique hf, Real.cot_eq_cos_div_sin]
  field_simp
  linear_combination (4*x^2) * Real.sin_sq_add_cos_sq (x/2)
end UnitaryProducts.Paper
