-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_integralM_zero_of_kernel_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:47.866742+00:00
-- url     : https://prove2.me/submissions/b7d3e240-40b8-40d5-9ae4-586279eabbcb

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_68.hex_4a.Thm_Auto_planeRescale_integralFctKernel_eq


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (c : ℝ) (hc : 0 < c) (psi : SchwartzMap ℝ ℝ)
    (hzero : (fun v : RealPlane => c * integralFctKernel (fun x => psi x)
      (WithLp.toLp 2 ![v.1, v.2])) = 0) (s : ℝ) :
    aux_leftBumpOneShort_integralM s psi = 0 := by
  have hbase : (fun v : RealPlane => integralFctKernel (fun x => psi x)
      (WithLp.toLp 2 ![v.1, v.2])) = 0 := by
    funext v
    have hv := congrFun hzero v
    exact (mul_eq_zero.mp hv).resolve_left hc.ne'
  funext y
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y.1 0, y.2 0]
  have hplane := planeRescale_integralFctKernel_eq s (fun x => psi x) u
  change aux_integralFctKernelAtScale s (fun x => psi x) u = 0
  rw [← hplane]
  change s⁻¹ ^ 2 * integralFctKernel (fun x => psi x)
    (WithLp.toLp 2 ![s⁻¹ * u 0, s⁻¹ * u 1]) = 0
  rw [show integralFctKernel (fun x => psi x)
      (WithLp.toLp 2 ![s⁻¹ * u 0, s⁻¹ * u 1]) = 0 by
        exact congrFun hbase (s⁻¹ * u 0, s⁻¹ * u 1)]
  ring
end Auto
