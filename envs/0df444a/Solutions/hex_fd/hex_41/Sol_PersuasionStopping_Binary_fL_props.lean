-- Prove2me | solution 1 for PersuasionStopping.Binary.fL_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:53:03.614926+00:00
-- url     : https://prove2.me/submissions/2fe2382c-94fc-4b32-929a-33e8aa27e5a4

import Mathlib
import Definitions.hex_5c.hex_d2.Def_PersuasionStopping_Binary

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open PersuasionStopping PersuasionStopping.Binary

namespace FLAux

lemma stopDensity_le (t1 t2 : ℝ) : stopDensity t1 t2 ≤ volume.restrict (Ioo t1 t2) := by
  unfold stopDensity
  calc (volume.restrict (Ioo t1 t2)).withDensity (fun t => ENNReal.ofReal (exp (t1 - t)))
      ≤ (volume.restrict (Ioo t1 t2)).withDensity 1 := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        simp only [Pi.one_apply, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
        linarith [hs.1]
    _ = _ := withDensity_one

lemma emb : MeasurableEmbedding (Prod.mk (bvec 0 : Bool → ℝ) : ℝ → (Bool → ℝ) × ℝ) :=
  measurableEmbedding_prodMk_left _

/-- Integral of a function against `fL`. -/
lemma integral_fL (μ0 t1 t2 : ℝ) (hc0 : 0 ≤ 2 * μ0 - t1) (hc1 : 2 * μ0 - t1 ≤ 1)
    (φ : (Bool → ℝ) × ℝ → ℝ) (hφ : IntegrableOn (fun s => φ (bvec 0, s)) (Ioo t1 t2)) :
    ∫ p, φ p ∂(fL μ0 t1 t2) = (1 - (2 * μ0 - t1)) * φ (bvec 0, t1) +
      (2 * μ0 - t1) * (∫ s in Ioo t1 t2, exp (t1 - s) * φ (bvec 0, s)) +
      (2 * μ0 - t1) * exp (t1 - t2) * φ (bvec (muStar μ0 t1 t2), t2) := by
  have hν : Integrable (fun s => φ (bvec 0, s)) (stopDensity t1 t2) :=
    Integrable.mono_measure hφ (stopDensity_le t1 t2)
  have hi1 : Integrable φ (ENNReal.ofReal (1 - (2 * μ0 - t1)) • Measure.dirac (bvec 0, t1)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable φ (ENNReal.ofReal (2 * μ0 - t1) •
      (stopDensity t1 t2).map (fun t => (bvec 0, t))) :=
    ((emb.integrable_map_iff).2 hν).smul_measure ENNReal.ofReal_ne_top
  have hi3 : Integrable φ (ENNReal.ofReal ((2 * μ0 - t1) * exp (t1 - t2)) •
      Measure.dirac (bvec (muStar μ0 t1 t2), t2)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold fL
  rw [integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, emb.integral_map]
  have hd : ∫ s, φ (bvec 0, s) ∂(stopDensity t1 t2) =
      ∫ s in Ioo t1 t2, exp (t1 - s) * φ (bvec 0, s) := by
    unfold stopDensity
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    congr 1; funext s
    rw [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]
  rw [hd, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal (mul_nonneg hc0 (exp_pos _).le)]
  simp only [smul_eq_mul]

lemma Ioo_eq_Ioc (a b : ℝ) (g : ℝ → ℝ) : ∫ s in Ioo a b, g s = ∫ s in Ioc a b, g s :=
  integral_Ioc_eq_integral_Ioo.symm

lemma int_exp (t1 a b : ℝ) (hab : a ≤ b) :
    ∫ s in Ioo a b, exp (t1 - s) = exp (t1 - a) - exp (t1 - b) := by
  rw [Ioo_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -exp (t1 - s))]
  · ring
  · intro x _
    have := (((hasDerivAt_id x).const_sub t1).exp).neg
    convert this using 1 <;> first | (funext s; simp) | simp
  · exact (by fun_prop : Continuous fun s => exp (t1 - s)).intervalIntegrable _ _

lemma int_exp_lin (t1 a b : ℝ) (hab : a ≤ b) :
    ∫ s in Ioo a b, exp (t1 - s) * (1 - s) = b * exp (t1 - b) - a * exp (t1 - a) := by
  rw [Ioo_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s * exp (t1 - s))]
  · intro x _
    have h1 : HasDerivAt (fun s => s * exp (t1 - s)) (1 * exp (t1 - x) + x * (exp (t1 - x) * (0 - 1))) x :=
      (hasDerivAt_id' x).mul (((hasDerivAt_const x t1).sub (hasDerivAt_id' x)).exp)
    exact h1.congr_deriv (by ring)
  · exact (by fun_prop : Continuous fun s => exp (t1 - s) * (1 - s)).intervalIntegrable _ _

lemma int_cont (μ0 t1 t2 t : ℝ) (hc0 : 0 ≤ 2 * μ0 - t1) (hc1 : 2 * μ0 - t1 ≤ 1)
    (ψ : (Bool → ℝ) × ℝ → ℝ) (hψ : IntegrableOn (fun s => ψ (bvec 0, s)) (Ioo t1 t2)) :
    ∫ p in {p : (Bool → ℝ) × ℝ | t < p.2}, ψ p ∂(fL μ0 t1 t2) =
      (1 - (2 * μ0 - t1)) * (if t < t1 then ψ (bvec 0, t1) else 0) +
      (2 * μ0 - t1) * (∫ s in Ioo (max t1 t) t2, exp (t1 - s) * ψ (bvec 0, s)) +
      (2 * μ0 - t1) * exp (t1 - t2) *
        (if t < t2 then ψ (bvec (muStar μ0 t1 t2), t2) else 0) := by
  have hS : MeasurableSet {p : (Bool → ℝ) × ℝ | t < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  rw [← integral_indicator hS]
  have hfun : (fun s => {p : (Bool → ℝ) × ℝ | t < p.2}.indicator ψ (bvec 0, s)) =
      (Ioi t).indicator (fun s => ψ (bvec 0, s)) := by
    funext s; by_cases h : t < s <;> simp [Set.indicator, h]
  rw [integral_fL μ0 t1 t2 hc0 hc1 _ (by rw [hfun]; exact hψ.indicator measurableSet_Ioi)]
  have h2 : (fun s => exp (t1 - s) * {p : (Bool → ℝ) × ℝ | t < p.2}.indicator ψ (bvec 0, s)) =
      (Ioi t).indicator (fun s => exp (t1 - s) * ψ (bvec 0, s)) := by
    funext s; by_cases h : t < s <;> simp [Set.indicator, h]
  rw [h2, setIntegral_indicator measurableSet_Ioi]
  have h3 : Ioo t1 t2 ∩ Ioi t = Ioo (max t1 t) t2 := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi, max_lt_iff]; tauto
  rw [h3]
  by_cases ht1 : t < t1 <;> by_cases ht2 : t < t2 <;> simp [Set.indicator, ht1, ht2]

end FLAux

namespace FLAux

@[simp] lemma bvec_true (x : ℝ) : bvec x true = x := rfl
@[simp] lemma bvec_false (x : ℝ) : bvec x false = 1 - x := rfl

lemma mass_eq (μ0 t1 t2 : ℝ) (hc : 2 * μ0 - t1 ≠ 0) :
    (2 * μ0 - t1) * exp (t1 - t2) * muStar μ0 t1 t2 = μ0 := by
  have h : exp (t1 - t2) * exp (t2 - t1) = 1 := by rw [← exp_add]; simp
  calc _ = μ0 * ((2 * μ0 - t1) / (2 * μ0 - t1)) * (exp (t1 - t2) * exp (t2 - t1)) := by
          unfold muStar; ring
    _ = μ0 := by rw [div_self hc, h]; ring

lemma q_le_one (μ0 t1 t2 : ℝ) (hμ0 : 0 < μ0) (ht1μ : t1 < μ0) (ht2 : t2 ≤ muStarInv μ0 t1) :
    muStar μ0 t1 t2 ≤ 1 := by
  have hc : 0 < 2 * μ0 - t1 := by linarith
  have hpos : 0 < (2 * μ0 - t1) / μ0 := div_pos hc hμ0
  have h1 : exp (t2 - t1) ≤ (2 * μ0 - t1) / μ0 := by
    calc exp (t2 - t1) ≤ exp (log ((2 * μ0 - t1) / μ0)) := by
          apply exp_le_exp.2; unfold muStarInv at ht2; linarith
      _ = _ := exp_log hpos
  unfold muStar
  calc μ0 / (2 * μ0 - t1) * exp (t2 - t1) ≤ μ0 / (2 * μ0 - t1) * ((2 * μ0 - t1) / μ0) := by
        gcongr
    _ = 1 := by field_simp; exact div_self (by linarith)

lemma q_gt_half (μ0 t1 t2 : ℝ) (hμ0 : 0 < μ0) (ht1 : 0 ≤ t1) (ht12 : t1 < t2)
    (ht1μ : t1 < μ0) : 1 / 2 < muStar μ0 t1 t2 := by
  have hc : 0 < 2 * μ0 - t1 := by linarith
  have h1 : 1 < exp (t2 - t1) := Real.one_lt_exp_iff.2 (by linarith)
  have h2 : 1 / 2 ≤ μ0 / (2 * μ0 - t1) := by rw [le_div_iff₀ hc]; linarith
  unfold muStar
  nlinarith [mul_le_mul_of_nonneg_right h2 (exp_pos (t2 - t1)).le]

lemma bvec_mem (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : bvec x ∈ stdSimplex ℝ Bool := by
  refine ⟨fun b => ?_, ?_⟩
  · cases b <;> simp <;> linarith
  · simp

lemma Uhom_pos (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (x : Bool → ℝ) (t : ℝ)
    (hS : 0 < x true + x false) :
    (model Tbar μ0 vl vr hl hr).Uhom x t = max (x true) (x false) - (x true + x false) * t := by
  unfold Model.Uhom
  rw [Fintype.sum_bool, if_neg hS.ne']
  simp only [model, Pi.smul_apply, smul_eq_mul]
  rw [mul_sub, mul_max_of_nonneg _ _ hS.le, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hS.ne',
    one_mul, one_mul]

lemma Uhom_zero (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) (t : ℝ) :
    (model Tbar μ0 vl vr hl hr).Uhom 0 t = 0 := by
  unfold Model.Uhom; simp

end FLAux

namespace FLAux

lemma ion (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) : IntegrableOn g (Ioo a b) :=
  (hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self

lemma cb_lt (μ0 t1 t2 t : ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2) (ht1 : 0 ≤ t1) (ht12 : t1 < t2)
    (ht1μ : t1 < μ0) (ht : t < t1) :
    contBelief (fL μ0 t1 t2) t = bvec μ0 := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  have hm := mass_eq μ0 t1 t2 (by linarith)
  funext θ
  unfold contBelief
  rw [int_cont μ0 t1 t2 t hc0 hc1 _ (ion _ continuous_const _ _)]
  rw [max_eq_left ht.le, if_pos ht, if_pos (ht.trans ht12)]
  cases θ
  · simp only [bvec_false, sub_zero, mul_one]
    rw [int_exp _ _ _ ht12.le, sub_self, exp_zero]
    linear_combination (-1 : ℝ) * hm
  · simp only [bvec_true, mul_zero, integral_zero, add_zero, zero_add]
    exact hm

lemma cb_mid (μ0 t1 t2 t : ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2) (ht1 : 0 ≤ t1)
    (ht1μ : t1 < μ0) (ht : t1 ≤ t) (ht' : t < t2) :
    contBelief (fL μ0 t1 t2) t =
      fun b => if b then μ0 else (2 * μ0 - t1) * exp (t1 - t) - μ0 := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  have hm := mass_eq μ0 t1 t2 (by linarith)
  funext θ
  unfold contBelief
  rw [int_cont μ0 t1 t2 t hc0 hc1 _ (ion _ continuous_const _ _)]
  rw [max_eq_right ht, if_neg (not_lt.2 ht), if_pos ht']
  cases θ
  · simp only [bvec_false, sub_zero, mul_one, mul_zero, zero_add, Bool.false_eq_true, if_false]
    rw [int_exp _ _ _ ht'.le]
    linear_combination (-1 : ℝ) * hm
  · simp only [bvec_true, mul_zero, integral_zero, add_zero, zero_add, if_true]
    exact hm

lemma cb_ge (μ0 t1 t2 t : ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2) (ht1 : 0 ≤ t1) (ht12 : t1 < t2)
    (ht1μ : t1 < μ0) (ht : t2 ≤ t) :
    contBelief (fL μ0 t1 t2) t = 0 := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  funext θ
  unfold contBelief
  rw [int_cont μ0 t1 t2 t hc0 hc1 _ (ion _ continuous_const _ _)]
  rw [if_neg (by linarith), if_neg (not_lt.2 ht), Ioo_eq_empty (not_lt.2 (le_max_of_le_right ht))]
  simp

lemma cv (Tbar μ0 vl vr t1 t2 t : ℝ) (hl hr : ℝ → ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 ≤ muStarInv μ0 t1) :
    (model Tbar μ0 vl vr hl hr).contValue (fL μ0 t1 t2) t =
      (1 - (2 * μ0 - t1)) * (if t < t1 then 1 - t1 else 0) +
      (2 * μ0 - t1) * (t2 * exp (t1 - t2) - max t1 t * exp (t1 - max t1 t)) * (if t < t2 then 1 else 0) +
      (if t < t2 then μ0 - (2 * μ0 - t1) * exp (t1 - t2) * t2 else 0) := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  have hm := mass_eq μ0 t1 t2 (by linarith)
  have hq := q_gt_half μ0 t1 t2 hμ0 ht1 ht12 ht1μ
  unfold Model.contValue
  rw [int_cont μ0 t1 t2 t hc0 hc1 _ (ion _ (by simp only [model, bvec_true, bvec_false]; fun_prop) _ _)]
  simp only [model, bvec_true, bvec_false]
  have hmax0 : max (0 : ℝ) (1 - 0) = 1 := by norm_num
  have hmaxq : max (muStar μ0 t1 t2) (1 - muStar μ0 t1 t2) = muStar μ0 t1 t2 := by
    apply max_eq_left; linarith
  rw [hmax0, hmaxq]
  by_cases h2 : t < t2
  · rw [int_exp_lin _ _ _ (max_le ht12.le h2.le)]
    simp only [if_pos h2]
    split_ifs <;> linear_combination hm
  · rw [Ioo_eq_empty (not_lt.2 (le_max_of_le_right (not_lt.1 h2)))]
    simp only [if_neg h2, if_neg (show ¬ t < t1 by intro h; exact h2 (by linarith))]
    simp

end FLAux

namespace FLAux

lemma slack_lt (Tbar μ0 vl vr t1 t2 t : ℝ) (hl hr : ℝ → ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 ≤ muStarInv μ0 t1)
    (ht : t < t1) :
    (model Tbar μ0 vl vr hl hr).slack (fL μ0 t1 t2) t = t := by
  unfold Model.slack
  rw [cv Tbar μ0 vl vr t1 t2 t hl hr hμ0 hμ1 ht1 ht12 ht1μ ht2, cb_lt μ0 t1 t2 t hμ0 hμ1 ht1 ht12 ht1μ ht,
    Uhom_pos _ _ _ _ _ _ _ _ (by simp)]
  rw [if_pos ht, if_pos (ht.trans ht12), if_pos (ht.trans ht12), max_eq_left ht.le, sub_self, exp_zero]
  simp only [bvec_true, bvec_false]
  rw [max_eq_right (by linarith)]
  ring

lemma slack_ge (Tbar μ0 vl vr t1 t2 t : ℝ) (hl hr : ℝ → ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 ≤ muStarInv μ0 t1)
    (ht : t1 ≤ t) :
    (model Tbar μ0 vl vr hl hr).slack (fL μ0 t1 t2) t = 0 := by
  unfold Model.slack
  rw [cv Tbar μ0 vl vr t1 t2 t hl hr hμ0 hμ1 ht1 ht12 ht1μ ht2, if_neg (not_lt.2 ht),
    max_eq_right ht]
  by_cases h2 : t < t2
  · rw [cb_mid μ0 t1 t2 t hμ0 hμ1 ht1 ht1μ ht h2, if_pos h2, if_pos h2]
    have hS : 0 < (2 * μ0 - t1) * exp (t1 - t) := mul_pos (by linarith) (exp_pos _)
    have hS2 : (2 * μ0 - t1) * exp (t1 - t) ≤ 2 * μ0 := by
      have : exp (t1 - t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    rw [Uhom_pos _ _ _ _ _ _ _ _ (by simp only [if_true, Bool.false_eq_true, if_false]; linarith)]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [max_eq_left (by linarith)]
    ring
  · rw [cb_ge μ0 t1 t2 t hμ0 hμ1 ht1 ht12 ht1μ (not_lt.1 h2), Uhom_zero, if_neg h2, if_neg h2]
    ring

end FLAux

namespace FLAux

lemma fL_univ_ne_top (μ0 t1 t2 : ℝ) : fL μ0 t1 t2 univ ≠ ⊤ := by
  unfold fL
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [Measure.map_apply emb.measurable MeasurableSet.univ, preimage_univ]
    refine ne_top_of_le_ne_top ?_ (Measure.le_iff'.1 (stopDensity_le t1 t2) univ)
    simp [Real.volume_Ioo]
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

lemma fL_finite (μ0 t1 t2 : ℝ) : IsFiniteMeasure (fL μ0 t1 t2) :=
  ⟨lt_top_iff_ne_top.2 (fL_univ_ne_top μ0 t1 t2)⟩

lemma fL_prob (μ0 t1 t2 : ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2) (ht1 : 0 ≤ t1) (ht12 : t1 < t2)
    (ht1μ : t1 < μ0) : IsProbabilityMeasure (fL μ0 t1 t2) := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  have h := integral_fL μ0 t1 t2 hc0 hc1 (fun _ => (1 : ℝ)) (ion _ continuous_const _ _)
  rw [integral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  rw [int_exp _ _ _ ht12.le, sub_self, exp_zero] at h
  constructor
  rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, h]
  ring

lemma fL_zero (μ0 t1 t2 : ℝ) (hc0 : 0 ≤ 2 * μ0 - t1) (hc1 : 2 * μ0 - t1 ≤ 1)
    (S : Set ((Bool → ℝ) × ℝ)) (hS : MeasurableSet S) (h1 : (bvec 0, t1) ∉ S)
    (h2 : ∀ s ∈ Ioo t1 t2, (bvec 0, s) ∉ S) (h3 : (bvec (muStar μ0 t1 t2), t2) ∉ S) :
    fL μ0 t1 t2 S = 0 := by
  haveI := fL_finite μ0 t1 t2
  have hφ : IntegrableOn (fun s => S.indicator (1 : (Bool → ℝ) × ℝ → ℝ) (bvec 0, s)) (Ioo t1 t2) :=
    (integrableOn_zero).congr_fun (fun s hs => (indicator_of_notMem (h2 s hs) _).symm)
      measurableSet_Ioo
  have h := integral_fL μ0 t1 t2 hc0 hc1 _ hφ
  rw [integral_indicator_one hS, indicator_of_notMem h1, indicator_of_notMem h3,
    setIntegral_congr_fun measurableSet_Ioo
      (g := fun _ => (0 : ℝ)) (fun s hs => by simp [indicator_of_notMem (h2 s hs)])] at h
  simp only [mul_zero, integral_zero, add_zero] at h
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h

lemma fL_mean (μ0 t1 t2 : ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2) (ht1 : 0 ≤ t1) (ht12 : t1 < t2)
    (ht1μ : t1 < μ0) (θ : Bool) : ∫ p, p.1 θ ∂(fL μ0 t1 t2) = bvec μ0 θ := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  have hm := mass_eq μ0 t1 t2 (by linarith)
  rw [integral_fL μ0 t1 t2 hc0 hc1 _ (ion _ continuous_const _ _)]
  cases θ
  · simp only [bvec_false, sub_zero, mul_one]
    rw [int_exp _ _ _ ht12.le, sub_self, exp_zero]
    linear_combination (-1 : ℝ) * hm
  · simp only [bvec_true, mul_zero, integral_zero, add_zero, zero_add]
    exact hm

end FLAux

namespace FLAux

lemma fL_supp (μ0 t1 t2 : ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2) (ht1 : 0 ≤ t1) (ht12 : t1 < t2)
    (ht1μ : t1 < μ0) (p : (Bool → ℝ) × ℝ) (hp : InSupport (fL μ0 t1 t2) p) :
    (p.1 = bvec 0 ∧ p.2 ∈ Icc t1 t2) ∨ p = (bvec (muStar μ0 t1 t2), t2) := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  let K : Set ((Bool → ℝ) × ℝ) :=
    ({bvec 0} ×ˢ Icc t1 t2) ∪ {(bvec (muStar μ0 t1 t2), t2)}
  have hK : IsClosed K := (isClosed_singleton.prod isClosed_Icc).union isClosed_singleton
  by_contra hcon
  have hpK : p ∉ K := by
    intro h
    rcases h with h | h
    · exact hcon (Or.inl ⟨h.1, h.2⟩)
    · exact hcon (Or.inr h)
  have h := hp Kᶜ (hK.isOpen_compl.mem_nhds hpK)
  rw [fL_zero μ0 t1 t2 hc0 hc1 Kᶜ hK.isOpen_compl.measurableSet] at h
  · exact lt_irrefl _ h
  · simp only [mem_compl_iff, not_not]
    exact Or.inl ⟨rfl, ⟨le_rfl, ht12.le⟩⟩
  · intro s hs
    simp only [mem_compl_iff, not_not]
    exact Or.inl ⟨rfl, ⟨hs.1.le, hs.2.le⟩⟩
  · simp only [mem_compl_iff, not_not]
    exact Or.inr rfl

lemma fL_value (Tbar μ0 vl vr t1 t2 : ℝ) (hl hr : ℝ → ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (hlc : ContinuousOn hl (Ici 0)) :
    ∫ p, (model Tbar μ0 vl vr hl hr).V p.1 p.2 ∂(fL μ0 t1 t2) =
      (1 - (2 * μ0 - t1)) * (vl + hl t1) +
        (2 * μ0 - t1) * ((∫ s in t1..t2, exp (t1 - s) * (vl + hl s)) +
          exp (t1 - t2) * (vr + hr t2)) := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  have hq := q_gt_half μ0 t1 t2 hμ0 ht1 ht12 ht1μ
  have hV0 : ∀ s, (model Tbar μ0 vl vr hl hr).V (bvec 0) s = vl + hl s := by
    intro s; simp only [model, bvec_true]; norm_num
  have hVq : (model Tbar μ0 vl vr hl hr).V (bvec (muStar μ0 t1 t2)) t2 = vr + hr t2 := by
    simp only [model]; exact if_pos hq
  have hcont : ContinuousOn (fun s => vl + hl s) (Icc t1 t2) :=
    continuousOn_const.add (hlc.mono (fun s hs => le_trans ht1 hs.1))
  have hφ : IntegrableOn (fun s => (model Tbar μ0 vl vr hl hr).V (bvec 0, s).1 (bvec 0, s).2)
      (Ioo t1 t2) := by
    simp only [hV0]
    exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_fL μ0 t1 t2 hc0 hc1 (fun p => (model Tbar μ0 vl vr hl hr).V p.1 p.2) hφ]
  simp only [hV0, hVq]
  rw [Ioo_eq_Ioc, ← intervalIntegral.integral_of_le ht12.le]
  ring

end FLAux

open FLAux in
theorem solution (Tbar μ0 vl vr t1 t2 : ℝ) (hl hr : ℝ → ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 ≤ muStarInv μ0 t1)
    (hT : t2 ≤ Tbar) (hlc : ContinuousOn hl (Ici 0)) :
    (model Tbar μ0 vl vr hl hr).FeasibleR (fL μ0 t1 t2) ∧
    (∀ t, t < t1 → contBelief (fL μ0 t1 t2) t = bvec μ0) ∧
    (∀ t, t1 ≤ t → t < t2 →
      contBelief (fL μ0 t1 t2) t = fun b => if b then μ0 else (2 * μ0 - t1) * exp (t1 - t) - μ0) ∧
    (∀ t, t2 ≤ t → contBelief (fL μ0 t1 t2) t = 0) ∧
    (∀ t, 0 ≤ t → t < t1 → (model Tbar μ0 vl vr hl hr).slack (fL μ0 t1 t2) t = t) ∧
    (∀ t, t1 ≤ t → (model Tbar μ0 vl vr hl hr).slack (fL μ0 t1 t2) t = 0) ∧
    (∀ p, InSupport (fL μ0 t1 t2) p →
      (p.1 = bvec 0 ∧ p.2 ∈ Icc t1 t2) ∨ p = (bvec (muStar μ0 t1 t2), t2)) ∧
    ∫ p, (model Tbar μ0 vl vr hl hr).V p.1 p.2 ∂(fL μ0 t1 t2) =
      (1 - (2 * μ0 - t1)) * (vl + hl t1) +
        (2 * μ0 - t1) * ((∫ s in t1..t2, exp (t1 - s) * (vl + hl s)) +
          exp (t1 - t2) * (vr + hr t2)) := by
  have hc0 : 0 ≤ 2 * μ0 - t1 := by linarith
  have hc1 : 2 * μ0 - t1 ≤ 1 := by linarith
  have hq1 := q_le_one μ0 t1 t2 hμ0 ht1μ ht2
  have hq2 := q_gt_half μ0 t1 t2 hμ0 ht1 ht12 ht1μ
  have hDc : IsClosed (model Tbar μ0 vl vr hl hr).D :=
    (isClosed_stdSimplex ℝ Bool).prod isClosed_Icc
  have hmemD : ∀ x s, 0 ≤ x → x ≤ 1 → 0 ≤ s → s ≤ Tbar →
      (bvec x, s) ∉ (model Tbar μ0 vl vr hl hr).Dᶜ := by
    intro x s h0 h1 h2 h3
    simp only [mem_compl_iff, not_not]
    exact ⟨bvec_mem x h0 h1, ⟨h2, h3⟩⟩
  refine ⟨⟨⟨fL_prob μ0 t1 t2 hμ0 hμ1 ht1 ht12 ht1μ, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fL_zero μ0 t1 t2 hc0 hc1 _ hDc.isOpen_compl.measurableSet
      (hmemD 0 t1 le_rfl zero_le_one ht1 (by linarith))
      (fun s hs => hmemD 0 s le_rfl zero_le_one (by linarith [hs.1]) (by linarith [hs.2]))
      (hmemD _ t2 (by linarith) hq1 (by linarith) hT)
  · intro θ
    exact fL_mean μ0 t1 t2 hμ0 hμ1 ht1 ht12 ht1μ θ
  · intro t ht
    have h0 : 0 ≤ t := ht.1
    by_cases h : t < t1
    · rw [slack_lt Tbar μ0 vl vr t1 t2 t hl hr hμ0 hμ1 ht1 ht12 ht1μ ht2 h]; exact h0
    · rw [slack_ge Tbar μ0 vl vr t1 t2 t hl hr hμ0 hμ1 ht1 ht12 ht1μ ht2 (not_lt.1 h)]
  · exact fun t ht => cb_lt μ0 t1 t2 t hμ0 hμ1 ht1 ht12 ht1μ ht
  · exact fun t ht ht' => cb_mid μ0 t1 t2 t hμ0 hμ1 ht1 ht1μ ht ht'
  · exact fun t ht => cb_ge μ0 t1 t2 t hμ0 hμ1 ht1 ht12 ht1μ ht
  · exact fun t _ ht => slack_lt Tbar μ0 vl vr t1 t2 t hl hr hμ0 hμ1 ht1 ht12 ht1μ ht2 ht
  · exact fun t ht => slack_ge Tbar μ0 vl vr t1 t2 t hl hr hμ0 hμ1 ht1 ht12 ht1μ ht2 ht
  · exact fun p hp => fL_supp μ0 t1 t2 hμ0 hμ1 ht1 ht12 ht1μ p hp
  · exact fL_value Tbar μ0 vl vr t1 t2 hl hr hμ0 hμ1 ht1 ht12 ht1μ hlc
