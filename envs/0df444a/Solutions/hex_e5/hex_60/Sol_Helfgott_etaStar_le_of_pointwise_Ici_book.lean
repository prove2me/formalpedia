-- Prove2me | solution 1 for Helfgott.etaStar_le_of_pointwise_Ici_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T22:01:20.090154+00:00
-- url     : https://prove2.me/submissions/78720bfc-52e6-4d4f-9b4c-47f5db585d29

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_1f.hex_b6.Thm_Helfgott_etaStar_mellin_decomp_book
import Theorems.hex_ca.hex_16.Thm_Helfgott_etaTwo_expSum_le_trivial_book
set_option maxHeartbeats 2000000
open MeasureTheory Real Set Filter
open scoped BigOperators Classical Topology

namespace Helfgott

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by unfold phi; positivity

theorem integrable_phi : Integrable phi := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [phi, Real.rpow_two]
  rw [show -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]

theorem etaStar_le_of_pointwise_Ici_book (x w₀ : ℝ) (G : ℝ → ℝ) (α : AddCircle (1 : ℝ))
    (hx : 0 < x) (hw₀ : 0 < w₀)
    (hpw : ∀ w ∈ Set.Ici w₀,
      ‖coordinatedExpSum etaTwo (w * (x / 49)) α‖ ≤ G w * (w * (x / 49)))
    (hGi : IntegrableOn (fun w => G w * phi w) (Set.Ici w₀)) :
    ‖coordinatedExpSum etaStar x α‖
      ≤ (x / 49) * ((∫ w in Set.Ici w₀, G w * phi w) + 17 * ∫ w in Set.Ioo 0 w₀, phi w) := by
  set y := x / 49 with hy_def
  have hy0 : 0 < y := by rw [hy_def]; positivity
  have hff : ∀ w, w * (x / 49) = w * y := by intro w; rw [hy_def]
  set B : ℝ → ℝ := fun w =>
    (Set.Ioo 0 w₀).indicator (fun w => 17 * y * phi w) w +
      (Set.Ici w₀).indicator (fun w => y * (G w * phi w)) w with hB
  have hφi : IntegrableOn (fun w => 17 * y * phi w) univ :=
    (integrable_phi.const_mul (17 * y)).integrableOn
  have I1 : Integrable ((Set.Ioo 0 w₀).indicator (fun w => 17 * y * phi w))
      (volume.restrict (Set.Ioi 0)) :=
    (IntegrableOn.integrable_indicator (hφi.mono_set (subset_univ _)) measurableSet_Ioo).restrict
  have I2 : Integrable ((Set.Ici w₀).indicator (fun w => y * (G w * phi w)))
      (volume.restrict (Set.Ioi 0)) :=
    (IntegrableOn.integrable_indicator (hGi.const_mul y) measurableSet_Ici).restrict
  have hBi : Integrable B (volume.restrict (Set.Ioi 0)) := I1.add I2
  have hpt : ∀ w ∈ Set.Ioi (0:ℝ), ‖coordinatedExpSum etaTwo (w * y) α‖ * (phi w / w) ≤ B w := by
    intro w (hw : 0 < w)
    have hφw : 0 ≤ phi w / w := div_nonneg (phi_nonneg w) hw.le
    rcases lt_or_ge w w₀ with h1 | h1
    · have hBw : B w = 17 * y * phi w := by
        rw [hB]
        simp [Set.indicator, Set.mem_Ioo, Set.mem_Ici, hw, h1]
      rw [hBw]
      have htriv := etaTwo_expSum_le_trivial_book (w * y) (mul_pos hw hy0) α
      calc ‖coordinatedExpSum etaTwo (w * y) α‖ * (phi w / w)
          ≤ 17 * (w * y) * (phi w / w) := mul_le_mul_of_nonneg_right htriv hφw
        _ = 17 * y * phi w := by field_simp
    · have hBw : B w = y * (G w * phi w) := by
        rw [hB]
        simp [Set.indicator, Set.mem_Ioo, Set.mem_Ici, hw, h1]
      rw [hBw]
      have hp := hpw w h1
      rw [hff w] at hp
      calc ‖coordinatedExpSum etaTwo (w * y) α‖ * (phi w / w)
          ≤ G w * (w * y) * (phi w / w) := mul_le_mul_of_nonneg_right hp hφw
        _ = y * (G w * phi w) := by field_simp
  refine (etaStar_mellin_decomp_book x hx α).trans ?_
  have hf0 : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun w => ‖coordinatedExpSum etaTwo (w * y) α‖ * (phi w / w) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun w (hw : 0 < w) =>
      mul_nonneg (norm_nonneg _) (div_nonneg (phi_nonneg w) hw.le))
  refine (integral_mono_of_nonneg hf0 hBi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hpt))).trans (le_of_eq ?_)
  simp only [hB]
  rw [integral_add I1 I2, setIntegral_indicator measurableSet_Ioo,
    setIntegral_indicator measurableSet_Ici,
    inter_eq_right.2 Set.Ioo_subset_Ioi_self,
    (inter_eq_right (s := Set.Ioi (0:ℝ)) (t := Set.Ici w₀)).2 (Set.Ici_subset_Ioi.2 hw₀),
    integral_const_mul, integral_const_mul]
  ring

end Helfgott
open Helfgott

theorem solution (x w₀ : ℝ) (G : ℝ → ℝ) (α : AddCircle (1 : ℝ))
    (hx : 0 < x) (hw₀ : 0 < w₀)
    (hpw : ∀ w ∈ Set.Ici w₀,
      ‖coordinatedExpSum etaTwo (w * (x / 49)) α‖ ≤ G w * (w * (x / 49)))
    (hGi : IntegrableOn (fun w => G w * phi w) (Set.Ici w₀)) :
    ‖coordinatedExpSum etaStar x α‖
      ≤ (x / 49) * ((∫ w in Set.Ici w₀, G w * phi w) + 17 * ∫ w in Set.Ioo 0 w₀, phi w) :=
  Helfgott.etaStar_le_of_pointwise_Ici_book x w₀ G α hx hw₀ hpw hGi
