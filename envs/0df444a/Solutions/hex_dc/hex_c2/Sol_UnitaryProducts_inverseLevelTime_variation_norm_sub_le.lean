-- Prove2me | solution 1 for UnitaryProducts.inverseLevelTime_variation_norm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:19.48238+00:00
-- url     : https://prove2.me/submissions/d06e0c0e-ce85-4924-9313-01f1fadfbd63

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_40.hex_84.Thm_UnitaryProducts_Gauge_inverseLevelTime_norm_sub_le
public import Theorems.hex_b0.hex_b0.Thm_UnitaryProducts_gauge_of_boundedVariation
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero


attribute [local simp] UnitaryProducts.variationGauge_self

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology NNReal ENNReal
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ}
    (hbv : BoundedVariationOn H (Icc 0 T)) (hT : 0 ≤ T) {n j : ℕ} (hj : j < n)
    {x y : ℝ}
    (hx : x ∈ Ioo (inverseLevelTime (variationGauge H 0) T n j)
      (inverseLevelTime (variationGauge H 0) T n (j + 1)))
    (hy : y ∈ Ioo (inverseLevelTime (variationGauge H 0) T n j)
      (inverseLevelTime (variationGauge H 0) T n (j + 1))) :
    ‖H x - H y‖ ≤ variationGauge H 0 T / n := by
  simpa only [variationGauge_self, sub_zero] using
    Gauge.inverseLevelTime_norm_sub_le (gauge_of_boundedVariation hbv) hT hj hx hy
end UnitaryProducts
