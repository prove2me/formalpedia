-- Prove2me | solution 1 for UnitaryProducts.Dressed.norm_frameExtension_le_center_profile
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:37.46116+00:00
-- url     : https://prove2.me/submissions/d6adc945-5b29-466b-aa83-dcd09aa3055a

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Theorems.hex_2d.hex_36.Thm_UnitaryProducts_Dressed_norm_frameExtension_le_center


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory Real
noncomputable section
open UnitaryProducts UnitaryProducts.Dressed
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Dressed
theorem _root_.solution {h D Ybar : 𝕄} (hh : h.IsHermitian)
    {q L : ℝ} (hD : ‖D‖ ≤ L)
    (hcenter : ‖frameExtension h D Ybar (1 / 2)‖ ≤ q * L) (s : ℝ) :
    ‖frameExtension h D Ybar (s+1/2)‖ ≤ (q+s^2/2)*L := by
  have hb := norm_frameExtension_le_center h D Ybar hh (s+1/2)
  rw [add_sub_cancel_right] at hb
  exact (hb.trans (add_le_add hcenter
    (mul_le_mul_of_nonneg_left hD (by positivity)))).trans_eq (by ring)
end UnitaryProducts.Dressed
