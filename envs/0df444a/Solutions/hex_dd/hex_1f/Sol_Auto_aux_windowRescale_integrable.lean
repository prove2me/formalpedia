-- Prove2me | solution 1 for Auto.aux_windowRescale_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:46.680581+00:00
-- url     : https://prove2.me/submissions/78ed1363-97be-4763-82aa-0276f2a903f7

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (t : ℝ) (ht : 0 < t) :
    Integrable (aux_windowRescale phi t) := by
  unfold aux_windowRescale
  convert (phi.integrable.comp_mul_left' (inv_ne_zero ht.ne')).const_mul t⁻¹ using 1
end Auto
