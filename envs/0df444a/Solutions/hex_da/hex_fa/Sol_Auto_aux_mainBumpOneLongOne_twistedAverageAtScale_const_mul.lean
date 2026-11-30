-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:57.635464+00:00
-- url     : https://prove2.me/submissions/d184dc85-618f-420a-afe9-71c6c7e89380

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (c : ℝ)
    (phi : ℝ → ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) :
    twistedAverageAtScale s (fun u => c * phi u) f =
      fun x => c * twistedAverageAtScale s phi f x := by
  funext x
  unfold twistedAverageAtScale
  unfold aux_twistedAverageAtScale aux_twistedAverage
  calc
    (∫ q : ℝ, s⁻¹ * (c * phi (s⁻¹ * q)) * ∏ i,
      f i (x + q • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) =
        ∫ q : ℝ, c *
          (s⁻¹ * phi (s⁻¹ * q) * ∏ i,
            f i (x + q • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) := by
          apply integral_congr_ae
          filter_upwards [] with q
          ring
    _ = _ := integral_const_mul _ _
end Auto
