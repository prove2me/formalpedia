-- Prove2me | solution 1 for quantitative_analytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:20:41.45435+00:00
-- url     : https://prove2.me/submissions/6edf9379-b116-44a4-8ecb-e8ece62f5b64

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_34.hex_4d.Thm_partial_trace_counting
public import Theorems.hex_54.hex_e8.Thm_lintegral_Ico_posTrace_holL_le
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_c8.hex_d4.Thm_kyFan_add_spectralTail
public import Theorems.hex_1a.hex_c6.Thm_tail_integral_pos_aux


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {m : ℕ} (hm : 1 ≤ m)
    (hlam : dirichletEigenvalue (F '' ball 0 1) m ≤ ENNReal.ofReal (k ^ 2)) :
    ENNReal.ofReal (4 * π * m) + 2 * ∫⁻ r in Ico 0 1, spectralTail m (holL F k r) ≤
        ENNReal.ofReal (k ^ 2) * volume (F '' ball 0 1) ∧
      0 < ∫⁻ r in Ico 0 1, spectralTail m (holL F k r) := by
  have hballU : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  refine ⟨?_, tail_integral_pos_aux k (hF.mono hballU) (hinj.mono hballU) hk m⟩
  have hfan := partial_trace_counting F U hU hDU hF hinj hk hm hlam
  have htr := lintegral_Ico_posTrace_holL_le k (hF.mono hballU) (hinj.mono hballU)
  have h4 : ENNReal.ofReal (4 * π * m) = 2 * ENNReal.ofReal (2 * π * m) := by
    rw [show 4 * π * m = 2 * (2 * π * m) by ring, ENNReal.ofReal_mul (by norm_num)]
    simp
  have hk2 : 2 * ENNReal.ofReal (k ^ 2 / 2) = ENNReal.ofReal (k ^ 2) := by
    rw [show k ^ 2 = 2 * (k ^ 2 / 2) by ring, ENNReal.ofReal_mul (by norm_num)]
    simp
  calc ENNReal.ofReal (4 * π * m) + 2 * ∫⁻ r in Ico 0 1, spectralTail m (holL F k r)
      = 2 * (ENNReal.ofReal (2 * π * m) + ∫⁻ r in Ico 0 1, spectralTail m (holL F k r)) := by
        rw [h4, mul_add]
    _ ≤ 2 * ((∫⁻ r in Ico 0 1, kyFan m (holL F k r)) +
          ∫⁻ r in Ico 0 1, spectralTail m (holL F k r)) := by gcongr
    _ ≤ 2 * ∫⁻ r in Ico 0 1, (kyFan m (holL F k r) + spectralTail m (holL F k r)) := by
        gcongr; exact le_lintegral_add _ _
    _ = 2 * ∫⁻ r in Ico 0 1, posTrace (holL F k r) := by
        simp_rw [kyFan_add_spectralTail]
    _ ≤ 2 * (ENNReal.ofReal (k ^ 2 / 2) * volume (F '' ball 0 1)) := by gcongr
    _ = ENNReal.ofReal (k ^ 2) * volume (F '' ball 0 1) := by rw [← mul_assoc, hk2]
