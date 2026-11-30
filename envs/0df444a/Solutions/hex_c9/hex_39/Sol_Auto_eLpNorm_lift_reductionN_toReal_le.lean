-- Prove2me | solution 1 for Auto.eLpNorm_lift_reductionN_toReal_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:02:23.401964+00:00
-- url     : https://prove2.me/submissions/78fba92b-4eff-42c3-af82-7c96c3980687

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_d2.hex_4d.Thm_Auto_eLpNorm_liftPlaneKernel
public import Theorems.hex_a4.hex_57.Thm_Auto_CnReduction_nonneg
public import Theorems.hex_bf.hex_79.Thm_Auto_nReduction


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    (eLpNorm (aux_liftPlaneKernel (reductionNKernel n D h j)) 1 volume).toReal ≤
      C_nReduction := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector 1 × RealVector 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hbound :
      eLpNorm (aux_liftPlaneKernel (reductionNKernel n D h j)) 1 volume ≤
        ENNReal.ofReal C_nReduction := by
    rw [eLpNorm_liftPlaneKernel _ (nReduction hn D h j).1]
    exact (nReduction hn D h j).2
  calc
    (eLpNorm (aux_liftPlaneKernel (reductionNKernel n D h j)) 1 volume).toReal ≤
        (ENNReal.ofReal C_nReduction).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = C_nReduction := ENNReal.toReal_ofReal CnReduction_nonneg
end Auto
