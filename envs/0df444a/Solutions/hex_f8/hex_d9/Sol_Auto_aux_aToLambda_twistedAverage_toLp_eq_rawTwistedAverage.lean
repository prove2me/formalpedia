-- Prove2me | solution 1 for Auto.aux_aToLambda.twistedAverage_toLp_eq_rawTwistedAverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:25:25.691707+00:00
-- url     : https://prove2.me/submissions/35f65cb4-6ce3-4bb4-b332-116792223e81

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (x : RealVector (d + 1)) :
    twistedAverage phi (fun i z => f i z) (WithLp.toLp 2 x) =
      rawTwistedAverage phi f x := by
  unfold twistedAverage rawTwistedAverage rawTwistedFactor
  apply integral_congr_ae
  filter_upwards [] with r
  congr 1
end Auto.aux_aToLambda
