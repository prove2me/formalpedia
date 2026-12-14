-- Prove2me | solution 1 for BlindNRMLS.lemma_EC_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:25.615307+00:00
-- url     : https://prove2.me/submissions/9837940e-d0a9-41a9-beb1-efdd590f27b7

import Mathlib
import Definitions.hex_d9.hex_65.Def_BlindNRMLS_hardProblem

open MeasureTheory BlindNRMLS
open scoped ENNReal

private lemma bernoulli_atoms {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (bernoulliLaw a).real {1} = a ∧ (bernoulliLaw a).real {0} = 1 - a := by
  simp [measureReal_def, bernoulliLaw, unitClamp, min_eq_left ha'.le, max_eq_right ha.le,
    Measure.add_apply, Measure.smul_apply, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha'.le)]

private lemma llr_at_atom {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) (x : ℝ) (hx : ν.real {x} ≠ 0) :
    llr μ ν x = Real.log (μ.real {x} / ν.real {x}) := by
  have hi := Measure.setIntegral_toReal_rnDeriv h {x}
  rw [integral_singleton, smul_eq_mul, mul_comm] at hi
  rw [llr_def, ← (eq_div_iff hx).mpr hi]

private lemma bernoulli_integral {a : ℝ} (ha : 0 < a) (ha' : a < 1) (f : ℝ → ℝ) :
    Integrable f (bernoulliLaw a) ∧
      (∫ x, f x ∂bernoulliLaw a) = a * f 1 + (1 - a) * f 0 := by
  have hi (b x : ℝ) : Integrable f (ENNReal.ofReal b • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bernoulliLaw, unitClamp, min_eq_left ha'.le, max_eq_right ha.le]
  refine ⟨(hi _ _).add_measure (hi _ _), ?_⟩
  rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha'.le), smul_eq_mul, smul_eq_mul]

-- Compare the logarithmic remainder along the segment from a to b with a quadratic.
private lemma log_remainder_bound {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    2 * m * (a * Real.log (a / b) + (b - a)) ≤ (b - a) ^ 2 := by
  let d := b - a
  let u (t : ℝ) := a + t * d
  let F (t : ℝ) := (t * d) ^ 2 - 2 * m * (t * d - a * Real.log (u t))
  let G (t : ℝ) := 2 * t * d ^ 2 * (u t - m) / u t
  have hu (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : m ≤ u t := by
    dsimp [u, d]
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  have hF (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt F (G t) t := by
    have hpos := hm.trans_le (hu t ht)
    have hd : HasDerivAt (fun s : ℝ => s * d) d t := hasDerivAt_mul_const d
    have hdu : HasDerivAt u d t := hd.const_add a
    convert! (hd.pow 2).sub ((hd.sub ((hdu.log hpos.ne').const_mul a)).const_mul (2 * m))
      using 1
    dsimp [G]
    field_simp
    dsimp [u]
    ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => hF s (Set.Ioo_subset_Icc_self hs))
  have hmt := hu t (Set.Ioo_subset_Icc_self ht)
  have hG : 0 ≤ G t :=
    div_nonneg (mul_nonneg (by have := ht.1; positivity) (sub_nonneg.mpr hmt))
      (hm.trans_le hmt).le
  rw [he, sub_zero, div_one] at hG
  have h1 : u 1 = b := by dsimp [u, d]; ring
  have h0 : u 0 = a := by simp [u]
  simp only [F, h1, h0, one_mul, zero_mul, d] at hG
  rw [Real.log_div (hm.trans_le ha).ne' (hm.trans_le hb).ne']
  linarith only [hG]

theorem solution (p q : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    InformationTheory.klDiv (bernoulliLaw p) (bernoulliLaw q) =
        ENNReal.ofReal (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) ∧
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤
        1 / min (min p q) (min (1 - p) (1 - q)) * |p - q| ^ 2 := by
  constructor
  · have hpProb := bernoulliLaw_isProb p
    have hqProb := bernoulliLaw_isProb q
    have hac : bernoulliLaw p ≪ bernoulliLaw q := by
      unfold bernoulliLaw
      rw [show unitClamp q = q by simp [unitClamp, min_eq_left hq₁.le, max_eq_right hq₀.le]]
      exact Measure.AbsolutelyContinuous.add
        (Measure.smul_absolutelyContinuous.smul_right (ENNReal.ofReal_pos.mpr hq₀).ne')
        (Measure.smul_absolutelyContinuous.smul_right
          (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq₁)).ne')
    obtain ⟨hp1, hp0⟩ := bernoulli_atoms hp₀ hp₁
    obtain ⟨hq1, hq0⟩ := bernoulli_atoms hq₀ hq₁
    obtain ⟨hi, hv⟩ := bernoulli_integral hp₀ hp₁ (llr (bernoulliLaw p) (bernoulliLaw q))
    rw [InformationTheory.klDiv_of_ac_of_integrable hac hi, hv,
      llr_at_atom hac 1 (by rw [hq1]; exact hq₀.ne'),
      llr_at_atom hac 0 (by rw [hq0]; exact (sub_pos.mpr hq₁).ne'),
      hp1, hq1, hp0, hq0]
    simp [measureReal_def]
  · let m := min (min p q) (min (1 - p) (1 - q))
    have hm : 0 < m := lt_min (lt_min hp₀ hq₀) (lt_min (sub_pos.mpr hp₁) (sub_pos.mpr hq₁))
    have h₁ : m ≤ min p q := min_le_left _ _
    have h₀ : m ≤ min (1 - p) (1 - q) := min_le_right _ _
    have h := log_remainder_bound hm (le_min_iff.mp h₁).1 (le_min_iff.mp h₁).2
    have h' := log_remainder_bound hm (le_min_iff.mp h₀).1 (le_min_iff.mp h₀).2
    rw [sq_abs, div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]
    linarith only [h, h']
