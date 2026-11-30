-- Prove2me | solution 1 for Auto.planeRescale_schwartzKernel_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:27:00.350324+00:00
-- url     : https://prove2.me/submissions/3507ad2a-8202-4328-8f66-4422a4b26846

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_68.hex_4a.Thm_Auto_planeRescale_integralFctKernel_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (s : ℝ) (psi : ℝ → ℝ) (K : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hK : ∀ u : EuclideanSpace ℝ (Fin 2), K u = integralFctKernel psi u)
    (u : EuclideanSpace ℝ (Fin 2)) :
    aux_planeRescale s
      (fun v : RealPlane => K (WithLp.toLp 2 ![v.1, v.2]))
      (u 0, u 1) =
      aux_integralFctKernelAtScale s psi u := by
  rw [show aux_planeRescale s
      (fun v : RealPlane => K (WithLp.toLp 2 ![v.1, v.2])) (u 0, u 1) =
      aux_planeRescale s
        (fun v : RealPlane => integralFctKernel psi (WithLp.toLp 2 ![v.1, v.2]))
        (u 0, u 1) by
          unfold aux_planeRescale
          congr 2
          exact hK _]
  exact planeRescale_integralFctKernel_eq s psi u
end Auto
