-- Prove2me | solution 1 for GlobalTheory.PolarCompare.polar_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:06:10.764955+00:00
-- url     : https://prove2.me/submissions/9aa7346e-1e70-422e-9892-1b4a330a1003

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_d7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentG
import Theorems.hex_24.hex_16.Thm_GlobalTheory_PolarCompare_abs_sqrt_sub_one_le
import Theorems.hex_2f.hex_5f.Thm_GlobalTheory_PolarCompare_abs_qf_le
import Theorems.hex_52.hex_a9.Thm_GlobalTheory_PolarCompare_exp_bounds
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_CompactDualQuot_polarPt_none
import Theorems.hex_c4.hex_f1.Thm_GlobalTheory_CompactDualQuot_polarPt_some
import Theorems.hex_99.hex_cb.Thm_GlobalTheory_CompactDualQuot_sg_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.PolarCompare
namespace GlobalTheory.PolarCompare
theorem _root_.solution (P Q P' Q' : ℕ) (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (t : ℝ)
    (ht : 1 < t) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u : ℝ × Sp P' Q',
      u.1 ∈ Set.Ioo (-Real.pi) Real.pi →
      (tanGauge u < t⁻¹ * r → ptGauge e (polarPt e u) < r) ∧
      (ptGauge e (polarPt e u) < r → tanGauge u < t * r) := by
  have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have hti0 : 0 < t⁻¹ := inv_pos.2 (by linarith)
  have hd : (0 : ℝ) < min (1 / 2) (min ((t - 1) / 3) (1 - t⁻¹)) := by
    refine lt_min (by norm_num) (lt_min ?_ ?_) <;> linarith
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr u hu
  obtain ⟨hr0, hr1⟩ := hr
  rw [lt_min_iff, lt_min_iff] at hr1
  obtain ⟨hr1, hr2, hr3⟩ := hr1
  obtain ⟨b1, b2, b3⟩ := exp_bounds u.1 (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
  have hq := abs_qf_le u.2
  have ha : |Real.sqrt (1 - sg (e none) * qf u.2) - 1| ≤ (∑ i, ‖u.2 i‖) ^ 2 := by
    refine (abs_sqrt_sub_one_le _).trans (le_trans (le_of_eq ?_) hq)
    rw [abs_mul]
    rcases sg_eq (e none) with h | h <;> simp [h]
  have hN : |‖polarPt e u (e none) - 1‖ - ‖Complex.exp ((u.1 : ℂ) * Complex.I) - 1‖|
      ≤ (∑ i, ‖u.2 i‖) ^ 2 := by
    refine (abs_norm_sub_norm_le _ _).trans (le_trans (le_of_eq ?_) ha)
    rw [polarPt_none]
    set a := Real.sqrt (1 - sg (e none) * qf u.2)
    have : (a : ℂ) * Complex.exp ((u.1 : ℂ) * Complex.I) - 1 -
        (Complex.exp ((u.1 : ℂ) * Complex.I) - 1) =
        ((a - 1 : ℝ) : ℂ) * Complex.exp ((u.1 : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hS : 0 ≤ ∑ i, ‖u.2 i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN0 := norm_nonneg (polarPt e u (e none) - 1)
  have hT := abs_nonneg u.1
  unfold tanGauge ptGauge
  simp only [polarPt_some]
  obtain ⟨n1, n2⟩ := abs_le.1 hN
  generalize ‖polarPt e u (e none) - 1‖ = N at *
  generalize ‖Complex.exp ((u.1 : ℂ) * Complex.I) - 1‖ = E at *
  generalize ∑ i, ‖u.2 i‖ = S at *
  generalize |u.1| = T at *
  constructor
  · intro h
    have h1 : t⁻¹ * r < r := by nlinarith
    have h2 : S ≤ r := by linarith
    have h3 : S ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hS h2 2
    nlinarith
  · intro h
    have h2 : S ≤ r := by linarith
    have h3 : S ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hS h2 2
    have h4 : r ^ 2 ≤ r := by nlinarith
    have h5 : T ≤ 4 * r := by linarith
    have h6 := b3 (by linarith)
    have h7 : T ^ 3 ≤ (4 * r) ^ 3 := pow_le_pow_left₀ hT h5 3
    have h8 : r ^ 3 ≤ r ^ 2 / 2 := by nlinarith [sq_nonneg r]
    have h9 : 3 * r ^ 2 ≤ (t - 1) * r := by nlinarith
    nlinarith
end GlobalTheory.PolarCompare
