-- Prove2me | solution 7 for AvramDividend.Classical.vcstar_unrestricted_verification_regularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T07:40:38.226656+00:00
-- url     : https://prove2.me/submissions/86a297b0-ae00-4ef8-91e6-2641f2225a56

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Theorems.hex_b4.hex_02.Thm_AvramDividend_Classical_vcstar_zero_basic_verification_boundary
import Theorems.hex_e9.hex_09.Thm_AvramDividend_Classical_vcstar_smooth_of_zero_cstar
import Theorems.hex_c6.hex_16.Thm_AvramDividend_Classical_vcstar_basic_boundary_regular_of_positive_cstar
import Theorems.hex_88.hex_37.Thm_AvramDividend_Classical_vcstar_global_C1_bv_positive_barrier
import Theorems.hex_22.hex_f3.Thm_AvramDividend_Classical_gaussian_vcstar_global_C2_of_corrected_exit_identity
import Theorems.hex_3e.hex_4f.Thm_AvramDividend_Classical_two_sided_exit_before_ruin_identity_corrected

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hc : cstar W < ⊤)
    (h_smooth : 0 < X.σ ∨ X.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) :
    ContinuousOn (vcstar W) (Ici 0) ∧
      0 ≤ vcstar W 0 ∧
      (∀ y < 0, vcstar W y = 0) ∧
      ((¬ X.BoundedVariation → ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) ∧
       (X.BoundedVariation → ContDiffOn ℝ 1 (vcstar W) (Ioi 0))) := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ cstar W) with hc0 | hcpos
  · have hc0eq : (0 : ℝ≥0∞) = cstar W := hc0
    have hBound :=
      vcstar_zero_basic_verification_boundary X hX q hq W hW hc0eq.symm
    have hC2 := vcstar_smooth_of_zero_cstar W hc0eq.symm
    exact ⟨hBound.1, hBound.2.1, hBound.2.2,
      ⟨fun _ => hC2, fun _ => hC2.of_le (by norm_num)⟩⟩
  · have hcposlt : (0 : ℝ≥0∞) < cstar W := hcpos
    have hBound :=
      vcstar_basic_boundary_regular_of_positive_cstar X hX q hq W hW hc hcposlt
    have hBVimp : X.BoundedVariation → ContDiffOn ℝ 1 (vcstar W) (Ioi 0) := by
      intro hbv
      exact vcstar_global_C1_bv_positive_barrier X hX q hq W hW hc hcposlt hbv
    have hNBVimp : ¬ X.BoundedVariation → ContDiffOn ℝ 2 (vcstar W) (Ioi 0) := by
      intro hnbv
      rcases h_smooth with hσ | hBV | hC2hyp
      · have hExit : ∀ a x : ℝ, 0 < a → 0 < x → x ≤ a →
            twoSidedExitExpectationCorrected X q a x =
              ENNReal.ofReal (W x / W a) := by
          intro a x ha hx hxa
          exact two_sided_exit_before_ruin_identity_corrected
            X hX q hq W hW a x ha (le_of_lt hx) hxa
        exact gaussian_vcstar_global_C2_of_corrected_exit_identity
          X hX q hq W hW hc hcposlt hσ hExit
      · exact absurd hBV hnbv
      · exact hC2hyp
    exact ⟨hBound.1, hBound.2.1, hBound.2.2, ⟨hNBVimp, hBVimp⟩⟩
