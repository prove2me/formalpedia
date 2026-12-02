-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.ptwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:11:49.771666+00:00
-- url     : https://prove2.me/submissions/abac49c1-20fa-44af-a81b-152a4655e2bd

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_cd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cs_tsum
import Theorems.hex_9e.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_Tm
import Theorems.hex_61.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_sum_w_le
import Theorems.hex_d2.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_out
import Theorems.hex_15.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP P.q).Sec P.q) {B : ℝ} (hB0 : 0 ≤ B)
  (hB : ∀ t, ‖β t‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2)
include hI hP hA hβ hB0 hB
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (x : Vsp X.dim) :
    ENNReal.ofReal (‖sP X I P.q β x‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖x‖ ^ 2)) ≤ 2 * PhiE hI hP β x := by
  obtain ⟨hs, hle⟩ := sum_w_le hI hP hA (uc (IR I) x)
  set w : Qc X I → ℝ := fun c => wc X I P.q c x with hw
  set N : Qc X I → ℝ := fun c => ‖β (wmap (IR I) (x - ((Quotient.out c : X.L) : Vsp X.dim)))‖ *
    Real.exp (-(P.q * Real.pi) * ‖wmap (IR I) (x - ((Quotient.out c : X.L) : Vsp X.dim))‖ ^ 2 / 2) with hN
  have hw0 : ∀ c, 0 ≤ w c := fun c => (Real.exp_pos _).le
  have hN0 : ∀ c, 0 ≤ N c := fun c => by positivity
  have hN2 : ∀ c, N c ^ 2 = (YB hI hP P.q).ptN2 P.q β (wmap (IR I) (x - ((Quotient.out c : X.L) : Vsp X.dim))) := by
    intro c
    simp only [hN, GT.ptN2, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hNB : ∀ c, N c ≤ B := by
    intro c
    have h := hB (wmap (IR I) (x - ((Quotient.out c : X.L) : Vsp X.dim)))
    have h2 := hN2 c
    unfold GT.ptN2 at h2
    rw [← h2] at h
    exact (pow_le_pow_iff_left₀ (hN0 c) hB0 two_ne_zero).1 h
  have hw_s : Summable w := hs
  have hwN2 : Summable (fun c => w c * N c ^ 2) :=
    Summable.of_nonneg_of_le (fun c => mul_nonneg (hw0 c) (sq_nonneg _))
      (fun c => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hN0 c) (hNB c) 2) (hw0 c)) (hw_s.mul_right _)
  have hwN : Summable (fun c => w c * N c) :=
    Summable.of_nonneg_of_le (fun c => mul_nonneg (hw0 c) (hN0 c))
      (fun c => mul_le_mul_of_nonneg_left (hNB c) (hw0 c)) (hw_s.mul_right _)
  have hT : ∀ c, ‖Tc X I P.q β c x‖ = Real.exp (P.q * Real.pi * ‖x‖ ^ 2 / 2) * (w c * N c) := by
    intro c
    rw [Tc, norm_Tm hI, uc_sub, ← uQ_out]
    simp only [hw, hN, wc]; ring
  have hTs : Summable (fun c => ‖Tc X I P.q β c x‖) := by
    simp only [hT]; exact hwN.mul_left _
  have hnorm : ‖sP X I P.q β x‖ ≤ Real.exp (P.q * Real.pi * ‖x‖ ^ 2 / 2) * ∑' c, w c * N c := by
    refine (norm_tsum_le_tsum_norm hTs).trans (le_of_eq ?_)
    simp only [hT, tsum_mul_left]
  have hcs := cs_tsum w N hw0 hN0 hw_s hwN2 hwN
  have hf : ‖sP X I P.q β x‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖x‖ ^ 2) ≤
      2 * ∑' c, w c * N c ^ 2 := by
    set E1 := Real.exp (P.q * Real.pi * ‖x‖ ^ 2 / 2)
    have hE : E1 ^ 2 * Real.exp (-(P.q * Real.pi) * ‖x‖ ^ 2) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add,
        show ((2 : ℕ) : ℝ) * (P.q * Real.pi * ‖x‖ ^ 2 / 2) + -(P.q * Real.pi) * ‖x‖ ^ 2 = 0 by
          push_cast; ring, Real.exp_zero]
    have hS0 : 0 ≤ ∑' c, w c * N c := tsum_nonneg fun c => mul_nonneg (hw0 c) (hN0 c)
    have h1 : ‖sP X I P.q β x‖ ^ 2 ≤ (E1 * ∑' c, w c * N c) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc ‖sP X I P.q β x‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖x‖ ^ 2)
        ≤ (E1 * ∑' c, w c * N c) ^ 2 * Real.exp (-(P.q * Real.pi) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (∑' c, w c * N c) ^ 2 * (E1 ^ 2 * Real.exp (-(P.q * Real.pi) * ‖x‖ ^ 2)) := by ring
      _ = (∑' c, w c * N c) ^ 2 := by rw [hE, mul_one]
      _ ≤ (∑' c, w c) * ∑' c, w c * N c ^ 2 := hcs
      _ ≤ 2 * ∑' c, w c * N c ^ 2 :=
          mul_le_mul_of_nonneg_right hle (tsum_nonneg fun c => mul_nonneg (hw0 c) (sq_nonneg _))
  refine (ENNReal.ofReal_le_ofReal hf).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_tsum_of_nonneg (fun c => mul_nonneg (hw0 c) (sq_nonneg _)) hwN2]
  unfold PhiE
  simp only [hN2, hw]
end ReciprocityTheory.ChartRestriction.G.I2.Col
