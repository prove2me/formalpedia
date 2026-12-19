-- Prove2me | solution 1 for ReputationExit.single_crossing_quantitative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:04:20.612324+00:00
-- url     : https://prove2.me/submissions/9558282a-1661-4fa5-9091-82e2a458bd8a

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
import Theorems.hex_7f.hex_37.Thm_ReputationExit_gain_cutoff_monotone

set_option autoImplicit false



/-!
# Analytic estimates for first-order dominance with non-log-concave noise

Priors `p` with a log-derivative bound `|p'| ≤ (S + g) p`, `g ≥ 0` integrable, and noise `q` squeezed
between multiples of `exp (-|e|)`.
-/

namespace ReputationExit.FX

open MeasureTheory Set Filter Topology Real

noncomputable section

section ratio

variable {p p' g : ℝ → ℝ} {S G0 : ℝ}

lemma p'_meas (hpd : ∀ t, HasDerivAt p (p' t) t) : Measurable p' := by
  have : deriv p = p' := funext fun t => (hpd t).deriv
  rw [← this]; exact measurable_deriv p

/-- Ratio bound from the log-derivative bound. -/
lemma ratio_le (hpd : ∀ t, HasDerivAt p (p' t) t) (hp : ∀ t, 0 < p t) (hg : ∀ t, 0 ≤ g t)
    (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (t θ : ℝ) :
    p t ≤ p θ * exp (S * |t - θ| + G0) := by
  have hlog : ∀ x ∈ uIcc θ t, HasDerivAt (fun y => Real.log (p y)) (p' x / p x) x :=
    fun x _ => (hpd x).log (hp x).ne'
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hfm : AEStronglyMeasurable (fun x => p' x / p x) volume :=
    ((p'_meas hpd).div hpc.measurable).aestronglyMeasurable
  have hbd : ∀ x, ‖p' x / p x‖ ≤ S + g x := by
    intro x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp x), div_le_iff₀ (hp x)]
    exact hb x
  have : IsFiniteMeasure (volume.restrict (uIoc θ t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hSg : Integrable (fun x => S + g x) (volume.restrict (uIoc θ t)) :=
    (integrable_const S).add hgi.integrableOn
  have hint : IntervalIntegrable (fun x => p' x / p x) volume θ t := by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' hSg hfm.restrict (Eventually.of_forall hbd)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hint
  have h1 : Real.log (p t) - Real.log (p θ) ≤ S * |t - θ| + G0 := by
    rw [← hftc]
    calc (∫ x in θ..t, p' x / p x) ≤ ‖∫ x in θ..t, p' x / p x‖ := le_abs_self _
      _ ≤ ∫ x in uIoc θ t, ‖p' x / p x‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ x in uIoc θ t, (S + g x) := by
          refine setIntegral_mono_on ?_ hSg measurableSet_uIoc (fun x _ => hbd x)
          exact Integrable.mono' hSg (hfm.norm.restrict) (Eventually.of_forall fun x => by
            rw [norm_norm]; exact hbd x)
      _ = S * |t - θ| + ∫ x in uIoc θ t, g x := by
          rw [integral_add (integrable_const S) hgi.integrableOn, setIntegral_const,
            measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
            mul_comm]
      _ ≤ S * |t - θ| + G0 := by
          have := setIntegral_le_integral (s := uIoc θ t) hgi (Eventually.of_forall hg)
          linarith
  have h2 : Real.log (p t) ≤ Real.log (p θ) + (S * |t - θ| + G0) := by linarith
  calc p t = exp (Real.log (p t)) := (exp_log (hp t)).symm
    _ ≤ exp (Real.log (p θ) + (S * |t - θ| + G0)) := exp_le_exp.2 h2
    _ = p θ * exp (S * |t - θ| + G0) := by rw [exp_add, exp_log (hp θ)]

end ratio

section est

variable {p q : ℝ → ℝ} {S G0 c1 c2 ς : ℝ}

/-- Posterior mass below `θ` (unnormalized). -/
def NN (p q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Iic θ, p t * q ((x - t) / ς)
/-- Posterior mass above `θ` (unnormalized). -/
def UU (p q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Ioi θ, p t * q ((x - t) / ς)
/-- Total posterior mass (unnormalized). -/
def ZZ (p q : ℝ → ℝ) (ς x : ℝ) : ℝ := ∫ t, p t * q ((x - t) / ς)

lemma exp_tail_Iic {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    ∫ t in Iic θ, K * exp (a * (t - θ)) = K / a := by
  have : (fun t => K * exp (a * (t - θ))) = fun t => (K * exp (-(a * θ))) * exp (a * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this, integral_const_mul, integral_exp_mul_Iic ha, mul_div_assoc', mul_assoc, ← exp_add]
  simp

lemma exp_tail_Ioi {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    ∫ t in Ioi θ, K * exp (-(a * (t - θ))) = K / a := by
  have : (fun t => K * exp (-(a * (t - θ)))) = fun t => (K * exp (a * θ)) * exp ((-a) * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this, integral_const_mul, integral_exp_mul_Ioi (by linarith), neg_div_neg_eq]
  have h : exp (a * θ) * exp (-a * θ) = 1 := by rw [← exp_add]; simp
  calc K * exp (a * θ) * (exp (-a * θ) / a) = K * (exp (a * θ) * exp (-a * θ)) / a := by ring
    _ = K / a := by rw [h, mul_one]

lemma exp_tail_Iic_int {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    IntegrableOn (fun t => K * exp (a * (t - θ))) (Iic θ) := by
  have : (fun t => K * exp (a * (t - θ))) = fun t => (K * exp (-(a * θ))) * exp (a * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this]; exact (integrableOn_exp_mul_Iic ha θ).const_mul _

lemma exp_tail_Ioi_int {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    IntegrableOn (fun t => K * exp (-(a * (t - θ)))) (Ioi θ) := by
  have : (fun t => K * exp (-(a * (t - θ)))) = fun t => (K * exp (a * θ)) * exp ((-a) * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this]; exact (integrableOn_exp_mul_Ioi (by linarith) θ).const_mul _

variable (hp : ∀ t, 0 < p t) (hpi : Integrable p)
  (hqc : Continuous q) (hc1 : 0 < c1)
  (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + G0))
  (hς : 0 < ς) (hS : 0 ≤ S) (hSς : S * ς ≤ 1 / 4)

include hc1 hlo in
lemma q_pos (e : ℝ) : 0 < q e := lt_of_lt_of_le (by positivity) (hlo e)

include hc1 hlo hhi in
lemma c2_pos : 0 < c2 := by
  have h := (hlo 0).trans (hhi 0)
  have h1 : 0 < c1 * exp (-|(0:ℝ)|) := by positivity
  exact pos_of_mul_pos_left (lt_of_lt_of_le h1 h) (exp_pos _).le

include hc1 hlo hhi in
lemma q_le (e : ℝ) : q e ≤ c2 :=
  (hhi e).trans (by
    have := c2_pos hc1 hlo hhi
    exact (mul_le_iff_le_one_right this).2 (exp_le_one_iff.2 (by simp [abs_nonneg])))

include hqc hpi hc1 hlo hhi in
lemma pq_int (x : ℝ) : Integrable (fun t => p t * q ((x - t) / ς)) := by
  refine hpi.mul_bdd (c := c2) ?_ (Eventually.of_forall fun t => ?_)
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const _)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (q_pos hc1 hlo _)]; exact q_le hc1 hlo hhi _

include hp hqc hpi hc1 hlo hhi hrat hς hSς in
/-- Mass below `θ` when `θ ≤ x`. -/
lemma NN_le {x θ : ℝ} (hθ : θ ≤ x) :
    NN p q ς x θ ≤ 4 / 3 * ς * (p θ * exp G0 * c2 * exp (-((x - θ) / ς))) := by
  have hc2 := c2_pos hc1 hlo hhi
  set K := p θ * exp G0 * c2 * exp (-((x - θ) / ς)) with hK
  have hK0 : 0 ≤ K := by have := hp θ; positivity
  have ha : 0 < 1 / ς - S := by
    have : S < 1 / ς := by rw [lt_div_iff₀ hς]; linarith
    linarith
  have hpt : ∀ t ∈ Iic θ, p t * q ((x - t) / ς) ≤ K * exp ((1 / ς - S) * (t - θ)) := by
    intro t ht
    have ht' : t ≤ θ := ht
    have hxt : 0 ≤ (x - t) / ς := div_nonneg (by linarith) hς.le
    have h1 := hrat t θ
    rw [abs_of_nonpos (by linarith : t - θ ≤ 0)] at h1
    have h2 := hhi ((x - t) / ς)
    rw [abs_of_nonneg hxt] at h2
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * -(t - θ) + G0)) * (c2 * exp (-((x - t) / ς))) :=
          mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
      _ = p θ * c2 * exp (S * -(t - θ) + G0 + -((x - t) / ς)) := by
          rw [exp_add (S * -(t - θ) + G0)]; ring
      _ = p θ * c2 * exp (G0 + -((x - θ) / ς) + (1 / ς - S) * (t - θ)) := by
          congr 2; field_simp; ring
      _ = K * exp ((1 / ς - S) * (t - θ)) := by
          rw [hK, exp_add (G0 + -((x - θ) / ς)), exp_add G0]; ring
  have hle : NN p q ς x θ ≤ K / (1 / ς - S) := by
    rw [NN, ← exp_tail_Iic ha θ K]
    exact setIntegral_mono_on (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (exp_tail_Iic_int ha θ K) measurableSet_Iic hpt
  refine hle.trans ?_
  rw [div_le_iff₀ ha]
  have : 1 / ς * ς = 1 := by field_simp
  nlinarith [mul_nonneg hK0 hς.le]

include hp hqc hpi hc1 hlo hhi hrat hς hSς in
/-- Mass above `θ` when `x ≤ θ`. -/
lemma UU_le {x θ : ℝ} (hθ : x ≤ θ) :
    UU p q ς x θ ≤ 4 / 3 * ς * (p θ * exp G0 * c2 * exp (-((θ - x) / ς))) := by
  have hc2 := c2_pos hc1 hlo hhi
  set K := p θ * exp G0 * c2 * exp (-((θ - x) / ς)) with hK
  have hK0 : 0 ≤ K := by have := hp θ; positivity
  have ha : 0 < 1 / ς - S := by
    have : S < 1 / ς := by rw [lt_div_iff₀ hς]; linarith
    linarith
  have hpt : ∀ t ∈ Ioi θ, p t * q ((x - t) / ς) ≤ K * exp (-((1 / ς - S) * (t - θ))) := by
    intro t ht
    have ht' : θ < t := ht
    have hxt : (x - t) / ς ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hς.le
    have h1 := hrat t θ
    rw [abs_of_nonneg (by linarith : 0 ≤ t - θ)] at h1
    have h2 := hhi ((x - t) / ς)
    rw [abs_of_nonpos hxt] at h2
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * (t - θ) + G0)) * (c2 * exp (-(-((x - t) / ς)))) :=
          mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
      _ = p θ * c2 * exp (S * (t - θ) + G0 + -(-((x - t) / ς))) := by
          rw [exp_add (S * (t - θ) + G0)]; ring
      _ = p θ * c2 * exp (G0 + -((θ - x) / ς) + -((1 / ς - S) * (t - θ))) := by
          congr 2; field_simp; ring
      _ = K * exp (-((1 / ς - S) * (t - θ))) := by
          rw [hK, exp_add (G0 + -((θ - x) / ς)), exp_add G0]; ring
  have hle : UU p q ς x θ ≤ K / (1 / ς - S) := by
    rw [UU, ← exp_tail_Ioi ha θ K]
    exact setIntegral_mono_on (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (exp_tail_Ioi_int ha θ K) measurableSet_Ioi hpt
  refine hle.trans ?_
  rw [div_le_iff₀ ha]
  have : 1 / ς * ς = 1 := by field_simp
  nlinarith [mul_nonneg hK0 hς.le]

include hp hc1 hlo hhi hrat hς hSς in
/-- Points below `θ ≤ x` carry at most the weight bound at `θ`. -/
lemma supA {x θ t : ℝ} (hθ : θ ≤ x) (ht : t ≤ θ) :
    p t * q ((x - t) / ς) ≤ p θ * exp G0 * c2 * exp (-((x - θ) / ς)) := by
  have hxt : 0 ≤ (x - t) / ς := div_nonneg (by linarith) hς.le
  have h1 := hrat t θ
  rw [abs_of_nonpos (by linarith : t - θ ≤ 0)] at h1
  have h2 := hhi ((x - t) / ς)
  rw [abs_of_nonneg hxt] at h2
  have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
  have hc2 := c2_pos hc1 hlo hhi
  have hex : S * -(t - θ) + G0 + -((x - t) / ς) ≤ G0 + -((x - θ) / ς) := by
    have : S * (θ - t) ≤ (θ - t) / ς := by
      rw [le_div_iff₀ hς]; nlinarith
    have e : (x - t) / ς = (x - θ) / ς + (θ - t) / ς := by field_simp; ring
    rw [e]; nlinarith
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * -(t - θ) + G0)) * (c2 * exp (-((x - t) / ς))) :=
        mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
    _ = p θ * c2 * exp (S * -(t - θ) + G0 + -((x - t) / ς)) := by
        rw [exp_add (S * -(t - θ) + G0)]; ring
    _ ≤ p θ * c2 * exp (G0 + -((x - θ) / ς)) := by
        have := hp θ
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hex) (by positivity)
    _ = p θ * exp G0 * c2 * exp (-((x - θ) / ς)) := by rw [exp_add]; ring

include hp hc1 hlo hhi hrat hς hSς in
/-- Points above `θ ≥ x` carry at most the weight bound at `θ`. -/
lemma supB {x θ t : ℝ} (hθ : x ≤ θ) (ht : θ ≤ t) :
    p t * q ((x - t) / ς) ≤ p θ * exp G0 * c2 * exp (-((θ - x) / ς)) := by
  have hxt : (x - t) / ς ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hς.le
  have h1 := hrat t θ
  rw [abs_of_nonneg (by linarith : 0 ≤ t - θ)] at h1
  have h2 := hhi ((x - t) / ς)
  rw [abs_of_nonpos hxt] at h2
  have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
  have hc2 := c2_pos hc1 hlo hhi
  have hex : S * (t - θ) + G0 + -(-((x - t) / ς)) ≤ G0 + -((θ - x) / ς) := by
    have : S * (t - θ) ≤ (t - θ) / ς := by
      rw [le_div_iff₀ hς]; nlinarith
    have e : -((x - t) / ς) = (θ - x) / ς + (t - θ) / ς := by field_simp; ring
    rw [neg_neg, show (x - t) / ς = -((θ - x) / ς + (t - θ) / ς) by rw [← e, neg_neg]]
    nlinarith
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * (t - θ) + G0)) * (c2 * exp (-(-((x - t) / ς)))) :=
        mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
    _ = p θ * c2 * exp (S * (t - θ) + G0 + -(-((x - t) / ς))) := by
        rw [exp_add (S * (t - θ) + G0)]; ring
    _ ≤ p θ * c2 * exp (G0 + -((θ - x) / ς)) := by
        have := hp θ
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hex) (by positivity)
    _ = p θ * exp G0 * c2 * exp (-((θ - x) / ς)) := by rw [exp_add]; ring

include hp hqc hpi hc1 hlo hhi hrat hς hSς hS in
/-- Every weight is controlled by the total mass. -/
lemma sup_le_ZZ (x t0 : ℝ) :
    p t0 * q ((x - t0) / ς) ≤ c2 / c1 * exp (5 / 4 + G0) / (2 * ς) * ZZ p q ς x := by
  have hc2 := c2_pos hc1 hlo hhi
  set e0 := (x - t0) / ς
  set m := p t0 * c1 * exp (-|e0|) * exp (-(5 / 4 + G0)) with hm
  have hm0 : 0 ≤ m := by have := hp t0; positivity
  have hpt : ∀ t ∈ Icc (t0 - ς) (t0 + ς), m ≤ p t * q ((x - t) / ς) := by
    intro t ht
    have hd : |t0 - t| ≤ ς := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1 := hrat t0 t
    have hSd : S * |t0 - t| ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left hd hS) hSς
    have hpt : p t0 * exp (-(1 / 4 + G0)) ≤ p t := by
      have : p t0 ≤ p t * exp (1 / 4 + G0) :=
        h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (hp t).le)
      calc p t0 * exp (-(1 / 4 + G0)) ≤ p t * exp (1 / 4 + G0) * exp (-(1 / 4 + G0)) :=
            mul_le_mul_of_nonneg_right this (exp_pos _).le
        _ = p t := by rw [mul_assoc, ← exp_add]; simp
    have het : |(x - t) / ς| ≤ |e0| + 1 := by
      have e : (x - t) / ς = e0 + (t0 - t) / ς := by simp only [e0]; field_simp; ring
      rw [e]
      have : |(t0 - t) / ς| ≤ 1 := by
        rw [abs_div, abs_of_pos hς, div_le_one hς]; exact hd
      exact (abs_add_le _ _).trans (by linarith)
    have hq := hlo ((x - t) / ς)
    have hq' : c1 * exp (-|e0|) * exp (-1) ≤ q ((x - t) / ς) := by
      refine le_trans ?_ hq
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hc1.le
    calc m = (p t0 * exp (-(1 / 4 + G0))) * (c1 * exp (-|e0|) * exp (-1)) := by
          rw [hm]; rw [show -(5 / 4 + G0) = -(1 / 4 + G0) + -1 by ring, exp_add]; ring
      _ ≤ p t * q ((x - t) / ς) := mul_le_mul hpt hq' (by positivity) (hp t).le
  have hpq0 : ∀ t, 0 ≤ p t * q ((x - t) / ς) := fun t =>
    mul_nonneg (hp t).le (q_pos hc1 hlo _).le
  have hint := pq_int hpi hqc hc1 hlo hhi (ς := ς) x
  have hZ : 2 * ς * m ≤ ZZ p q ς x := by
    have h1 : ∫ t in Icc (t0 - ς) (t0 + ς), m ≤ ∫ t in Icc (t0 - ς) (t0 + ς), p t * q ((x - t) / ς) :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc])) hint.integrableOn
        measurableSet_Icc hpt
    have h2 := setIntegral_le_integral (s := Icc (t0 - ς) (t0 + ς)) hint (Eventually.of_forall hpq0)
    rw [setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
    rw [ZZ]
    nlinarith
  have hq0 := hhi e0
  calc p t0 * q e0 ≤ p t0 * (c2 * exp (-|e0|)) := mul_le_mul_of_nonneg_left hq0 (hp t0).le
    _ = c2 / c1 * exp (5 / 4 + G0) * m := by
        have h : exp (5 / 4 + G0) * exp (-(5 / 4 + G0)) = 1 := by rw [← exp_add]; simp
        calc p t0 * (c2 * exp (-|e0|))
            = c2 / c1 * (exp (5 / 4 + G0) * exp (-(5 / 4 + G0))) * (p t0 * c1 * exp (-|e0|)) := by
              rw [h]; field_simp
          _ = c2 / c1 * exp (5 / 4 + G0) * m := by rw [hm]; ring
    _ ≤ c2 / c1 * exp (5 / 4 + G0) * (ZZ p q ς x / (2 * ς)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = c2 / c1 * exp (5 / 4 + G0) / (2 * ς) * ZZ p q ς x := by ring

end est

end

end ReputationExit.FX



/-!
# Derivatives of posterior masses and integration by parts
-/

namespace ReputationExit.FX

open MeasureTheory Set Filter Topology Real Metric

noncomputable section

section deriv

variable {p q q' : ℝ → ℝ} {Q' ς c1 c2 : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hqd in
lemma q_cont : Continuous q := continuous_iff_continuousAt.2 fun e => (hqd e).continuousAt

include hqd in
lemma q'_meas : Measurable q' := p'_meas hqd

lemma hasDerivAt_qs (hqd : ∀ e, HasDerivAt q (q' e) e) (x t : ℝ) :
    HasDerivAt (fun x => q ((x - t) / ς)) (q' ((x - t) / ς) / ς) x := by
  have h : HasDerivAt (fun x : ℝ => (x - t) / ς) (1 / ς) x :=
    ((hasDerivAt_id x).sub_const t).div_const ς
  have := (hqd ((x - t) / ς)).comp x h
  rw [show q' ((x - t) / ς) / ς = q' ((x - t) / ς) * (1 / ς) by ring]
  exact this

include hpi hp hqd hq'b hς hc1 hlo hhi in
/-- Differentiation under the integral sign for the posterior masses. -/
lemma hasDerivAt_wint (s : Set ℝ) (x0 : ℝ) :
    HasDerivAt (fun x => ∫ t in s, p t * q ((x - t) / ς))
      (∫ t in s, p t * (q' ((x0 - t) / ς) / ς)) x0 := by
  have hqc := q_cont hqd
  have hpm : AEStronglyMeasurable p (volume.restrict s) := hpi.aestronglyMeasurable.restrict
  have hFm : ∀ x, AEStronglyMeasurable (fun t => p t * q ((x - t) / ς)) (volume.restrict s) :=
    fun x => hpm.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _)).aestronglyMeasurable
  have hQ : 0 ≤ Q' := (abs_nonneg _).trans (hq'b 0)
  have hbound : ∀ x t, ‖p t * (q' ((x - t) / ς) / ς)‖ ≤ p t * (Q' / ς) := by
    intro x t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp t), abs_div, abs_of_pos hς]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq'b _) hς.le) (hp t).le
  have hbi : Integrable (fun t => p t * (Q' / ς)) (volume.restrict s) :=
    (hpi.mul_const _).integrableOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
    (F := fun x t => p t * q ((x - t) / ς)) (F' := fun x t => p t * (q' ((x - t) / ς) / ς))
    (bound := fun t => p t * (Q' / ς)) univ_mem (Eventually.of_forall hFm) ?_ ?_
    (Eventually.of_forall fun t x _ => hbound x t) hbi
    (Eventually.of_forall fun t x _ => (hasDerivAt_qs hqd x t).const_mul (p t))).2
  · exact (pq_int hpi hqc hc1 hlo hhi x0).integrableOn
  · exact hpm.mul (((q'_meas hqd).comp
      ((measurable_const.sub measurable_id).div_const _)).div_const _).aestronglyMeasurable

end deriv

section ibp

variable {p p' g q q' : ℝ → ℝ} {Q' ς c1 c2 S P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g)
  (hb : ∀ t, |p' t| ≤ (S + g t) * p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hpi hpd hpP hg hgi hb hqd hc1 hlo hhi in
lemma p'q_int (x : ℝ) : Integrable (fun t => p' t * q ((x - t) / ς)) := by
  have hqc := q_cont hqd
  have hc2 := c2_pos hc1 hlo hhi
  refine Integrable.mono' ((hpi.const_mul (c2 * S)).add (hgi.const_mul (c2 * P))) ?_
    (Eventually.of_forall fun t => ?_)
  · exact ((p'_meas hpd).mul (hqc.measurable.comp
      ((measurable_const.sub measurable_id).div_const _))).aestronglyMeasurable
  · have hq := q_le hc1 hlo hhi ((x - t) / ς)
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    have h1 : |p' t| * q ((x - t) / ς) ≤ (S + g t) * p t * c2 :=
      mul_le_mul (hb t) hq hq0 ((abs_nonneg _).trans (hb t))
    have h2 : g t * p t ≤ g t * P := mul_le_mul_of_nonneg_left (hpP t) (hg t)
    show |p' t| * q ((x - t) / ς) ≤ c2 * S * p t + c2 * P * g t
    nlinarith

include hpi hp hqd hq'b hς in
lemma pq'_int (s : Set ℝ) (x : ℝ) :
    IntegrableOn (fun t => p t * (q' ((x - t) / ς) / ς)) s := by
  have hpm : AEStronglyMeasurable p volume := hpi.aestronglyMeasurable
  refine (Integrable.mono' (hpi.mul_const (Q' / ς)) ?_ (Eventually.of_forall fun t => ?_)).integrableOn
  · exact hpm.mul (((q'_meas hqd).comp
      ((measurable_const.sub measurable_id).div_const _)).div_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp t), abs_div, abs_of_pos hς]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq'b _) hς.le) (hp t).le

include hp hpP hc1 hlo hhi hς in
lemma tend_atBot (x : ℝ) : Tendsto (fun t => p t * q ((x - t) / ς)) atBot (𝓝 0) := by
  have hc2 := c2_pos hc1 hlo hhi
  have h1 : Tendsto (fun t : ℝ => (x - t) / ς) atBot atTop :=
    (tendsto_atTop_add_const_left _ x tendsto_neg_atBot_atTop |>.congr (fun t => by ring)).atTop_div_const hς
  have h2 : Tendsto (fun t : ℝ => P * (c2 * exp (-|(x - t) / ς|))) atBot (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_abs_atTop_atTop.comp h1)).const_mul c2
    simpa using this.const_mul P
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun t => mul_nonneg (hp t).le (q_pos hc1 hlo _).le) (fun t => ?_)
  exact mul_le_mul (hpP t) (hhi _) (q_pos hc1 hlo _).le ((hp t).le.trans (hpP t))

include hp hpP hc1 hlo hhi hς in
lemma tend_atTop (x : ℝ) : Tendsto (fun t => p t * q ((x - t) / ς)) atTop (𝓝 0) := by
  have hc2 := c2_pos hc1 hlo hhi
  have h1 : Tendsto (fun t : ℝ => (t - x) / ς) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-x) tendsto_id |>.congr (fun t => by simp only [id]; ring)).atTop_div_const hς
  have h2 : Tendsto (fun t : ℝ => P * (c2 * exp (-|(x - t) / ς|))) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_abs_atTop_atTop.comp h1)).const_mul c2
    have e : ∀ t : ℝ, |(t - x) / ς| = |(x - t) / ς| := fun t => by
      rw [← abs_neg]; congr 1; ring
    simpa [Function.comp_def, e] using this.const_mul P
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun t => mul_nonneg (hp t).le (q_pos hc1 hlo _).le) (fun t => ?_)
  exact mul_le_mul (hpP t) (hhi _) (q_pos hc1 hlo _).le ((hp t).le.trans (hpP t))

lemma hasDerivAt_qt (hqd : ∀ e, HasDerivAt q (q' e) e) (x t : ℝ) :
    HasDerivAt (fun t => q ((x - t) / ς)) (-(q' ((x - t) / ς) / ς)) t := by
  have h : HasDerivAt (fun t : ℝ => (x - t) / ς) (-1 / ς) t := by
    simpa using ((hasDerivAt_id t).const_sub x).div_const ς
  have := (hqd ((x - t) / ς)).comp t h
  rw [show -(q' ((x - t) / ς) / ς) = q' ((x - t) / ς) * (-1 / ς) by ring]
  exact this

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi in
/-- Integration by parts below `θ`. -/
lemma ibp_Iic (x θ : ℝ) :
    ∫ t in Iic θ, p t * (q' ((x - t) / ς) / ς) =
      -(p θ * q ((x - θ) / ς)) + ∫ t in Iic θ, p' t * q ((x - t) / ς) := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hcont : Continuous (fun t => p t * q ((x - t) / ς)) :=
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have key := integral_Iic_mul_deriv_eq_deriv_mul (a := θ) (u := p) (u' := p')
    (v := fun t => q ((x - t) / ς)) (v' := fun t => -(q' ((x - t) / ς) / ς))
    (a' := p θ * q ((x - θ) / ς)) (b' := 0)
    (fun t _ => hpd t) (fun t _ => hasDerivAt_qt hqd x t)
    (by
      have := (pq'_int hpi hp hqd hq'b hς (Iic θ) x).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Iic
      simp [Pi.mul_apply])
    ((p'q_int hpi hpd hpP hg hgi hb hqd hc1 hlo hhi x).integrableOn)
    ((hcont.tendsto θ).mono_left nhdsWithin_le_nhds)
    (tend_atBot hp hpP hς hc1 hlo hhi x)
  have e : ∫ t in Iic θ, p t * -(q' ((x - t) / ς) / ς) =
      -∫ t in Iic θ, p t * (q' ((x - t) / ς) / ς) := by
    rw [← integral_neg]; congr 1; funext t; ring
  rw [e] at key
  linarith

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi in
/-- Integration by parts above `θ`. -/
lemma ibp_Ioi (x θ : ℝ) :
    ∫ t in Ioi θ, p t * (q' ((x - t) / ς) / ς) =
      p θ * q ((x - θ) / ς) + ∫ t in Ioi θ, p' t * q ((x - t) / ς) := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hcont : Continuous (fun t => p t * q ((x - t) / ς)) :=
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := θ) (u := p) (u' := p')
    (v := fun t => q ((x - t) / ς)) (v' := fun t => -(q' ((x - t) / ς) / ς))
    (a' := p θ * q ((x - θ) / ς)) (b' := 0)
    (fun t _ => hpd t) (fun t _ => hasDerivAt_qt hqd x t)
    (by
      have := (pq'_int hpi hp hqd hq'b hς (Ioi θ) x).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp [Pi.mul_apply])
    ((p'q_int hpi hpd hpP hg hgi hb hqd hc1 hlo hhi x).integrableOn)
    ((hcont.tendsto θ).mono_left nhdsWithin_le_nhds)
    (tend_atTop hp hpP hς hc1 hlo hhi x)
  have e : ∫ t in Ioi θ, p t * -(q' ((x - t) / ς) / ς) =
      -∫ t in Ioi θ, p t * (q' ((x - t) / ς) / ς) := by
    rw [← integral_neg]; congr 1; funext t; ring
  rw [e] at key
  linarith

end ibp


end

end ReputationExit.FX


/-!
# QS1: derivative of the Laplacian cutoff belief along the noise parametrization

`H(e) = N(y(e), Q(e)) / Z(y(e))` with `y(e) = Q(e) + ς e`, `Q` the noise cdf.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real Asymptotics ReputationExit.FX

noncomputable section

/-- The noise cdf. -/
def Qc (q : ℝ → ℝ) (e : ℝ) : ℝ := ∫ u in Iic e, q u

/-- The cutoff signal whose threshold state is `Qc e`. -/
def yy (q : ℝ → ℝ) (ς e : ℝ) : ℝ := Qc q e + ς * e

lemma Qc_hasDerivAt {q : ℝ → ℝ} (hqc : Continuous q) (hqi : Integrable q) (e : ℝ) :
    HasDerivAt (Qc q) (q e) e := by
  have h : ∀ x, Qc q x = Qc q 0 + ∫ u in (0 : ℝ)..x, q u := by
    intro x
    have := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := q) (a := 0) (b := x)
      hqi.integrableOn hqi.integrableOn
    unfold Qc; linarith
  have h2 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, q u) (q e) e :=
    intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable _ _)
      (hqc.stronglyMeasurableAtFilter _ _) hqc.continuousAt
  have h3 := h2.const_add (Qc q 0)
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun x => h x)

lemma yy_hasDerivAt {q : ℝ → ℝ} {ς : ℝ} (hqc : Continuous q) (hqi : Integrable q) (e : ℝ) :
    HasDerivAt (yy q ς) (q e + ς) e := by
  have h1 : HasDerivAt (fun x => ς * x) (ς * 1) e := (hasDerivAt_id e).const_mul ς
  have := (Qc_hasDerivAt hqc hqi e).add h1
  rw [mul_one] at this
  exact this

lemma yy_sub {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (e : ℝ) : (yy q ς e - Qc q e) / ς = e := by
  unfold yy; field_simp; ring

section comp

variable {p q q' : ℝ → ℝ} {Q' ς c1 c2 P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpc : Continuous p) (hpP : ∀ t, p t ≤ P)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hqd hq'b in
lemma q_lip (a b : ℝ) : |q a - q b| ≤ Q' * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q) (f' := q') (s := univ)
    (fun x _ => (hqd x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact hq'b x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- A remainder bounded by a product of two small increments is `o(e - e0)`. -/
lemma hasDerivAt_zero_of_bound {D X T : ℝ → ℝ} {e0 X' T' K : ℝ} (hX : HasDerivAt X X' e0)
    (hT : HasDerivAt T T' e0) (h0 : D e0 = 0)
    (hD : ∀ e, |D e| ≤ K * (|T e - T e0| * |X e - X e0|)) : HasDerivAt D 0 e0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [h0, sub_zero, smul_eq_mul, mul_zero]
  have hXo : (fun e => X e - X e0) =O[𝓝 e0] (fun e => e - e0) := hX.isBigO_sub
  have hTo : (fun e => T e - T e0) =o[𝓝 e0] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    have := (hT.continuousAt.tendsto).sub_const (T e0)
    simpa using this
  have hprod := hTo.mul_isBigO hXo
  simp only [one_mul] at hprod
  refine IsBigO.trans_isLittleO ?_ hprod
  refine IsBigO.of_bound K (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact hD e

include hpi hp hpc hpP hqd hq'b hς hc1 hlo hhi in
/-- Chain rule for the unnormalized mass below a moving threshold at a moving signal. -/
lemma hasDerivAt_NN_comp {X T : ℝ → ℝ} {e0 X' T' : ℝ} (hX : HasDerivAt X X' e0)
    (hT : HasDerivAt T T' e0) :
    HasDerivAt (fun e => NN p q ς (X e) (T e))
      ((∫ t in Iic (T e0), p t * (q' ((X e0 - t) / ς) / ς)) * X' +
        p (T e0) * q ((X e0 - T e0) / ς) * T') e0 := by
  have hqc := q_cont hqd
  set f : ℝ → ℝ → ℝ := fun x t => p t * q ((x - t) / ς) with hf
  have hfc : ∀ x, Continuous (f x) := fun x =>
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have hfi : ∀ x, Integrable (f x) := fun x => pq_int hpi hqc hc1 hlo hhi x
  -- split
  have hsplit : ∀ e, NN p q ς (X e) (T e) = NN p q ς (X e) (T e0) +
      ((∫ t in (T e0)..(T e), f (X e0) t) + ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t)) := by
    intro e
    have h1 := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := f (X e)) (a := T e0)
      (b := T e) (hfi _).integrableOn (hfi _).integrableOn
    have h2 : ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t) =
        (∫ t in (T e0)..(T e), f (X e) t) - ∫ t in (T e0)..(T e), f (X e0) t :=
      intervalIntegral.integral_sub ((hfc _).intervalIntegrable _ _) ((hfc _).intervalIntegrable _ _)
    unfold NN
    rw [h2]
    simp only [hf] at h1 ⊢
    linarith
  -- part 1
  have hA : HasDerivAt (fun e => NN p q ς (X e) (T e0))
      ((∫ t in Iic (T e0), p t * (q' ((X e0 - t) / ς) / ς)) * X') e0 :=
    (hasDerivAt_wint hpi hp hqd hq'b hς hc1 hlo hhi (Iic (T e0)) (X e0)).comp e0 hX
  -- part 2: FTC
  have hB0 : HasDerivAt (fun u => ∫ t in (T e0)..u, f (X e0) t) (f (X e0) (T e0)) (T e0) :=
    intervalIntegral.integral_hasDerivAt_right ((hfc _).intervalIntegrable _ _)
      ((hfc _).stronglyMeasurableAtFilter _ _) (hfc _).continuousAt
  have hB : HasDerivAt (fun e => ∫ t in (T e0)..(T e), f (X e0) t) (f (X e0) (T e0) * T') e0 :=
    hB0.comp e0 hT
  -- part 3: remainder
  have hQ : 0 ≤ Q' := (abs_nonneg _).trans (hq'b 0)
  have hP : 0 ≤ P := (hp 0).le.trans (hpP 0)
  have hC : HasDerivAt (fun e => ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t)) 0 e0 := by
    refine hasDerivAt_zero_of_bound (K := P * (Q' / ς)) hX hT (by simp) (fun e => ?_)
    have hb : ∀ t, ‖f (X e) t - f (X e0) t‖ ≤ P * (Q' / ς) * |X e - X e0| := by
      intro t
      simp only [hf, Real.norm_eq_abs]
      rw [← mul_sub, abs_mul, abs_of_pos (hp t)]
      have hl := q_lip hqd hq'b ((X e - t) / ς) ((X e0 - t) / ς)
      have h3 : |(X e - t) / ς - (X e0 - t) / ς| = |X e - X e0| / ς := by
        rw [← sub_div, abs_div, abs_of_pos hς]; ring_nf
      rw [h3] at hl
      calc p t * |q ((X e - t) / ς) - q ((X e0 - t) / ς)| ≤ P * (Q' * (|X e - X e0| / ς)) :=
            mul_le_mul (hpP t) hl (abs_nonneg _) hP
        _ = P * (Q' / ς) * |X e - X e0| := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T e0) (b := T e)
      (fun t _ => hb t)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ P * (Q' / ς) * |X e - X e0| * |T e - T e0| := this
      _ = P * (Q' / ς) * (|T e - T e0| * |X e - X e0|) := by ring
  have hsum := hA.add (hB.add hC)
  simp only [add_zero] at hsum
  have := hsum.congr_of_eventuallyEq (Eventually.of_forall fun e => hsplit e)
  simpa [hf] using this

end comp

section main

variable {p p' g q q' : ℝ → ℝ} {Q' ς c1 c2 S P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g)
  (hb : ∀ t, |p' t| ≤ (S + g t) * p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q)

/-- `A`: the prior-slope integral below the threshold. -/
def AA (p' q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Iic θ, p' t * q ((x - t) / ς)
/-- `B`: the prior-slope integral above the threshold. -/
def BB (p' q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Ioi θ, p' t * q ((x - t) / ς)

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- Derivative of the unnormalized mass below the cutoff threshold along `e`. -/
lemma hasDerivAt_Nt (e0 : ℝ) :
    HasDerivAt (fun e => NN p q ς (yy q ς e) (Qc q e))
      (-(ς * p (Qc q e0) * q e0) + (q e0 + ς) * AA p' q ς (yy q ς e0) (Qc q e0)) e0 := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have h := hasDerivAt_NN_comp hpi hp hpc hpP hqd hq'b hς hc1 hlo hhi
    (yy_hasDerivAt (ς := ς) hqc hqi e0) (Qc_hasDerivAt hqc hqi e0)
  rw [ibp_Iic hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi, yy_sub hς] at h
  refine h.congr_deriv ?_
  unfold AA; ring

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- Derivative of the total unnormalized mass along `e`. -/
lemma hasDerivAt_Zt (e0 : ℝ) :
    HasDerivAt (fun e => ZZ p q ς (yy q ς e))
      ((q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0))) e0 := by
  have hqc := q_cont hqd
  have h := (hasDerivAt_wint hpi hp hqd hq'b hς hc1 hlo hhi univ (yy q ς e0)).comp e0
    (yy_hasDerivAt (ς := ς) hqc hqi e0)
  simp only [Measure.restrict_univ] at h
  set x0 := yy q ς e0
  set θ0 := Qc q e0
  have hint : Integrable (fun t => p t * (q' ((x0 - t) / ς) / ς)) := by
    have := pq'_int hpi hp hqd hq'b hς univ x0
    simpa using this
  have hsplit : ∫ t, p t * (q' ((x0 - t) / ς) / ς) =
      (∫ t in Iic θ0, p t * (q' ((x0 - t) / ς) / ς)) +
        ∫ t in Ioi θ0, p t * (q' ((x0 - t) / ς) / ς) :=
    (intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn).symm
  rw [hsplit, ibp_Iic hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi,
    ibp_Ioi hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi] at h
  refine h.congr_deriv ?_
  unfold AA BB; ring

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- **Derivative of the Laplacian cutoff belief.** With `N = NN`, `Z = ZZ`, `A = AA`, `B = BB`
evaluated at the signal `y(e)` and threshold `Q(e)`:
`d/de (N/Z) = (-ς p(Q(e)) q(e) Z + (q(e)+ς)(A Z - N (A+B))) / Z²`. -/
theorem hasDerivAt_belief (e0 : ℝ) :
    HasDerivAt (fun e => NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e))
      ((-(ς * p (Qc q e0) * q e0) * ZZ p q ς (yy q ς e0) +
        (q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) * ZZ p q ς (yy q ς e0) -
          NN p q ς (yy q ς e0) (Qc q e0) *
            (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0)))) /
        ZZ p q ς (yy q ς e0) ^ 2) e0 := by
  have hqc := q_cont hqd
  have hZ : ZZ p q ς (yy q ς e0) ≠ 0 := by
    unfold ZZ
    refine (integral_pos_iff_support_of_nonneg (fun t => (mul_pos (hp t) (q_pos hc1 hlo _)).le)
      (pq_int hpi hqc hc1 hlo hhi _)).2 ?_ |>.ne'
    have : Function.support (fun t => p t * q ((yy q ς e0 - t) / ς)) = univ := by
      ext t
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (mul_pos (hp t) (q_pos hc1 hlo _)).ne'
    rw [this]; simp
  have h := (hasDerivAt_Nt hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi e0).div
    (hasDerivAt_Zt hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi e0) hZ
  refine h.congr_deriv ?_
  ring

end main

end

end ReputationExit.QS


/-!
# QS2: the covariance term of the Laplacian-belief derivative is small for priors whose score is
Lipschitz up to a part of small total mass.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

lemma two_sided_exp {b : ℝ} (hb : 0 < b) (θ K : ℝ) :
    Integrable (fun t => K * exp (-(b * |t - θ|))) ∧
      ∫ t, K * exp (-(b * |t - θ|)) = 2 * K / b := by
  have hIic : EqOn (fun t => K * exp (-(b * |t - θ|))) (fun t => K * exp (b * (t - θ))) (Iic θ) := by
    intro t ht
    simp only [mem_Iic] at ht
    simp only
    rw [abs_of_nonpos (by linarith)]; ring_nf
  have hIoi : EqOn (fun t => K * exp (-(b * |t - θ|))) (fun t => K * exp (-(b * (t - θ)))) (Ioi θ) := by
    intro t ht
    simp only [mem_Ioi] at ht
    simp only
    rw [abs_of_pos (by linarith)]
  have i1 : IntegrableOn (fun t => K * exp (-(b * |t - θ|))) (Iic θ) :=
    (exp_tail_Iic_int hb θ K).congr_fun hIic.symm measurableSet_Iic
  have i2 : IntegrableOn (fun t => K * exp (-(b * |t - θ|))) (Ioi θ) :=
    (exp_tail_Ioi_int hb θ K).congr_fun hIoi.symm measurableSet_Ioi
  have hint : Integrable (fun t => K * exp (-(b * |t - θ|))) := by
    have := i1.union i2
    rw [Iic_union_Ioi, integrableOn_univ] at this
    exact this
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi i1 i2, setIntegral_congr_fun measurableSet_Iic hIic,
    setIntegral_congr_fun measurableSet_Ioi hIoi, exp_tail_Iic hb, exp_tail_Ioi hb]
  ring

section bounds

variable {p q : ℝ → ℝ} {S Ω c2 ς : ℝ}

lemma w_le (hp : ∀ t, 0 < p t) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
    (hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω)) (hς : 0 < ς) (hc2 : 0 ≤ c2)
    (hqn : ∀ e, 0 ≤ q e) (x θ t : ℝ) :
    p t * q ((x - t) / ς) ≤
      p θ * c2 * exp (Ω + |x - θ| / ς) * exp (-((1 / ς - S) * |t - θ|)) := by
  have h1 : q ((x - t) / ς) ≤ c2 * exp (-(|x - t| / ς)) := by
    have := hhi ((x - t) / ς)
    rwa [abs_div, abs_of_pos hς] at this
  have hq0 : 0 ≤ c2 * exp (-(|x - t| / ς)) := by positivity
  have h2 : |t - θ| ≤ |x - t| + |x - θ| := by
    calc |t - θ| = |(x - θ) - (x - t)| := by ring_nf
      _ ≤ |x - θ| + |x - t| := abs_sub _ _
      _ = |x - t| + |x - θ| := by ring
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * |t - θ| + Ω)) * (c2 * exp (-(|x - t| / ς))) :=
        mul_le_mul (hrat t θ) h1 (hqn _) (mul_nonneg (hp θ).le (exp_pos _).le)
    _ = p θ * c2 * exp (S * |t - θ| + Ω - |x - t| / ς) := by
        rw [sub_eq_add_neg (S * |t - θ| + Ω), exp_add (S * |t - θ| + Ω)]; ring
    _ ≤ p θ * c2 * exp (Ω + |x - θ| / ς - (1 / ς - S) * |t - θ|) := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (mul_nonneg (hp θ).le hc2)
        have : |t - θ| / ς ≤ |x - t| / ς + |x - θ| / ς := by
          rw [← add_div]; exact div_le_div_of_nonneg_right h2 hς.le
        have e1 : (1 / ς - S) * |t - θ| = |t - θ| / ς - S * |t - θ| := by ring
        rw [e1]; linarith
    _ = p θ * c2 * exp (Ω + |x - θ| / ς) * exp (-((1 / ς - S) * |t - θ|)) := by
        rw [mul_assoc (p θ * c2), ← exp_add]; ring_nf

lemma abs_exp_le {a : ℝ} (ha : 0 < a) (r : ℝ) :
    |r| * exp (-(a * |r|)) ≤ 2 / a * exp (-(a / 2 * |r|)) := by
  have h1 : a / 2 * |r| ≤ exp (a / 2 * |r|) := by
    have := add_one_le_exp (a / 2 * |r|); linarith
  have h2 : |r| ≤ 2 / a * exp (a / 2 * |r|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  calc |r| * exp (-(a * |r|)) ≤ 2 / a * exp (a / 2 * |r|) * exp (-(a * |r|)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = 2 / a * exp (-(a / 2 * |r|)) := by
        rw [mul_assoc, ← exp_add]; ring_nf

lemma int_absw {w : ℝ → ℝ} {K0 a θ : ℝ} (ha : 0 < a) (hK : 0 ≤ K0) (hwm : Continuous w)
    (hw0 : ∀ t, 0 ≤ w t) (hw : ∀ t, w t ≤ K0 * exp (-(a * |t - θ|))) :
    Integrable (fun t => |t - θ| * w t) ∧ ∫ t, |t - θ| * w t ≤ 8 * K0 / a ^ 2 := by
  have hb : ∀ t, |t - θ| * w t ≤ (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) := by
    intro t
    calc |t - θ| * w t ≤ |t - θ| * (K0 * exp (-(a * |t - θ|))) :=
          mul_le_mul_of_nonneg_left (hw t) (abs_nonneg _)
      _ = K0 * (|t - θ| * exp (-(a * |t - θ|))) := by ring
      _ ≤ K0 * (2 / a * exp (-(a / 2 * |t - θ|))) :=
          mul_le_mul_of_nonneg_left (abs_exp_le ha _) hK
      _ = (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) := by ring
  obtain ⟨hi, hv⟩ := two_sided_exp (b := a / 2) (by linarith) θ (2 * K0 / a)
  have hm : AEStronglyMeasurable (fun t => |t - θ| * w t) volume :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).mul hwm).aestronglyMeasurable
  have hint : Integrable (fun t => |t - θ| * w t) :=
    Integrable.mono' hi hm (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hw0 t))]; exact hb t)
  refine ⟨hint, ?_⟩
  calc ∫ t, |t - θ| * w t ≤ ∫ t, (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) :=
        integral_mono hint hi hb
    _ = 8 * K0 / a ^ 2 := by rw [hv]; field_simp; ring

lemma int_s2w {w s2 : ℝ → ℝ} {K0 Ω : ℝ} (hwm : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hw : ∀ t, w t ≤ K0) (hs2 : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω) :
    Integrable (fun t => |s2 t| * w t) ∧ ∫ t, |s2 t| * w t ≤ K0 * Ω := by
  have hK : 0 ≤ K0 := (hw0 0).trans (hw 0)
  have hint : Integrable (fun t => |s2 t| * w t) :=
    hs2.abs.mul_bdd hwm.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 t)]; exact hw t)
  refine ⟨hint, ?_⟩
  calc ∫ t, |s2 t| * w t ≤ ∫ t, K0 * |s2 t| :=
        integral_mono hint (hs2.abs.const_mul K0) (fun t => by
          rw [mul_comm K0]; exact mul_le_mul_of_nonneg_left (hw t) (abs_nonneg _))
    _ = K0 * ∫ t, |s2 t| := integral_const_mul _ _
    _ ≤ K0 * Ω := mul_le_mul_of_nonneg_left hΩ hK

/-- The covariance identity and bound, for a generic positive weight `w`. -/
lemma cov_generic {w s1 s2 : ℝ → ℝ} {θ L2 : ℝ} (hwc : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hwi : Integrable w) (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|)
    (hs2w : Integrable (fun t => s2 t * w t)) (hdw : Integrable (fun t => |t - θ| * w t)) :
    |(∫ t in Iic θ, (s1 t + s2 t) * w t) * (∫ t, w t) -
        (∫ t in Iic θ, w t) * ((∫ t in Iic θ, (s1 t + s2 t) * w t) +
          ∫ t in Ioi θ, (s1 t + s2 t) * w t)| ≤
      (∫ t, w t) * (L2 * (∫ t, |t - θ| * w t) + ∫ t, |s2 t| * w t) := by
  have hL2 : 0 ≤ L2 := by
    have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
  have hs1c : Continuous s1 := by
    refine Metric.continuous_iff.2 fun t ε hε => ⟨ε / (L2 + 1), by positivity, fun t' ht' => ?_⟩
    rw [Real.dist_eq] at ht' ⊢
    calc |s1 t' - s1 t| ≤ L2 * |t' - t| := hs1 t' t
      _ ≤ (L2 + 1) * |t' - t| := by nlinarith [abs_nonneg (t' - t)]
      _ < (L2 + 1) * (ε / (L2 + 1)) := by gcongr
      _ = ε := by field_simp
  -- integrable pieces
  have hd1 : Integrable (fun t => (s1 t - s1 θ) * w t) := by
    refine Integrable.mono' (hdw.const_mul L2) ((hs1c.sub continuous_const).mul hwc).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 t), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs1 t θ) (hw0 t)
  have hs2a : Integrable (fun t => |s2 t| * w t) := by
    have := hs2w.abs
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [abs_mul, abs_of_nonneg (hw0 t)]
  have hsplit : ∀ s : Set ℝ, ∫ t in s, (s1 t + s2 t) * w t =
      s1 θ * (∫ t in s, w t) + (∫ t in s, (s1 t - s1 θ) * w t) + ∫ t in s, s2 t * w t := by
    intro s
    have h : ∀ t, (s1 t + s2 t) * w t = (s1 θ * w t + (s1 t - s1 θ) * w t) + s2 t * w t :=
      fun t => by ring
    simp_rw [h]
    have i1 : IntegrableOn (fun t => s1 θ * w t) s := (hwi.const_mul _).integrableOn
    have i2 : IntegrableOn (fun t => (s1 t - s1 θ) * w t) s := hd1.integrableOn
    have i3 : IntegrableOn (fun t => s2 t * w t) s := hs2w.integrableOn
    have i12 : IntegrableOn (fun t => s1 θ * w t + (s1 t - s1 θ) * w t) s := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  set N := ∫ t in Iic θ, w t
  set U := ∫ t in Ioi θ, w t
  have hZ : ∫ t, w t = N + U := (intervalIntegral.integral_Iic_add_Ioi hwi.integrableOn hwi.integrableOn).symm
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Iic fun t _ => hw0 t
  have hU0 : 0 ≤ U := setIntegral_nonneg measurableSet_Ioi fun t _ => hw0 t
  set A1 := ∫ t in Iic θ, (s1 t - s1 θ) * w t
  set B1 := ∫ t in Ioi θ, (s1 t - s1 θ) * w t
  set A2 := ∫ t in Iic θ, s2 t * w t
  set B2 := ∫ t in Ioi θ, s2 t * w t
  rw [hsplit, hsplit, hZ]
  have hkey : (s1 θ * N + A1 + A2) * (N + U) - N * (s1 θ * N + A1 + A2 + (s1 θ * U + B1 + B2)) =
      (A1 + A2) * U - N * (B1 + B2) := by ring
  rw [hkey]
  -- bounds on the pieces
  have bnd1 : ∀ s : Set ℝ, MeasurableSet s →
      |∫ t in s, (s1 t - s1 θ) * w t| ≤ L2 * ∫ t in s, |t - θ| * w t := by
    intro s hs
    calc |∫ t in s, (s1 t - s1 θ) * w t| ≤ ∫ t in s, |(s1 t - s1 θ) * w t| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in s, L2 * (|t - θ| * w t) := by
          refine setIntegral_mono_on hd1.abs.integrableOn (hdw.const_mul L2).integrableOn hs
            (fun t _ => ?_)
          rw [abs_mul, abs_of_nonneg (hw0 t), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hs1 t θ) (hw0 t)
      _ = L2 * ∫ t in s, |t - θ| * w t := integral_const_mul _ _
  have bnd2 : ∀ s : Set ℝ, |∫ t in s, s2 t * w t| ≤ ∫ t in s, |s2 t| * w t := by
    intro s
    calc |∫ t in s, s2 t * w t| ≤ ∫ t in s, |s2 t * w t| := abs_integral_le_integral_abs
      _ = ∫ t in s, |s2 t| * w t := by
          congr 1; funext t; rw [abs_mul, abs_of_nonneg (hw0 t)]
  have hD := intervalIntegral.integral_Iic_add_Ioi (b := θ) hdw.integrableOn hdw.integrableOn
  have hS2 := intervalIntegral.integral_Iic_add_Ioi (b := θ) hs2a.integrableOn hs2a.integrableOn
  have hA1 := bnd1 (Iic θ) measurableSet_Iic
  have hB1 := bnd1 (Ioi θ) measurableSet_Ioi
  have hA2 := bnd2 (Iic θ)
  have hB2 := bnd2 (Ioi θ)
  have hpos1 : 0 ≤ ∫ t in Iic θ, |t - θ| * w t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos2 : 0 ≤ ∫ t in Ioi θ, |t - θ| * w t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos3 : 0 ≤ ∫ t in Iic θ, |s2 t| * w t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos4 : 0 ≤ ∫ t in Ioi θ, |s2 t| * w t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have e1 : |(A1 + A2) * U - N * (B1 + B2)| ≤ (|A1| + |A2|) * U + N * (|B1| + |B2|) := by
    calc |(A1 + A2) * U - N * (B1 + B2)| ≤ |(A1 + A2) * U| + |N * (B1 + B2)| := abs_sub _ _
      _ = |A1 + A2| * U + N * |B1 + B2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hU0, abs_of_nonneg hN0]
      _ ≤ (|A1| + |A2|) * U + N * (|B1| + |B2|) := by
          gcongr <;> exact abs_add_le _ _
  have e2 : (|A1| + |A2|) * U + N * (|B1| + |B2|) ≤ (N + U) * (|A1| + |A2| + |B1| + |B2|) := by
    nlinarith [abs_nonneg A1, abs_nonneg A2, abs_nonneg B1, abs_nonneg B2]
  refine e1.trans (e2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc |A1| + |A2| + |B1| + |B2| ≤
      L2 * ((∫ t in Iic θ, |t - θ| * w t) + ∫ t in Ioi θ, |t - θ| * w t) +
        ((∫ t in Iic θ, |s2 t| * w t) + ∫ t in Ioi θ, |s2 t| * w t) := by nlinarith
    _ = L2 * (∫ t, |t - θ| * w t) + ∫ t, |s2 t| * w t := by rw [hD, hS2]

end bounds

section neg

variable {p p' s1 s2 q q' : ℝ → ℝ} {Q' ς c1 c2 S P L2 Ω : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hp' : ∀ t, p' t = p t * (s1 t + s2 t))
  (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
  (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q) (hSς : S * ς ≤ 1 / 4)

set_option maxHeartbeats 1000000 in
include hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς in
/-- **Strict decrease of the Laplacian belief** at a cutoff quantile `e0` where the prior score
is Lipschitz up to a part of small mass. -/
theorem belief_deriv_neg (e0 : ℝ)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * |e0|) * (15 * L2 * ς + Ω / ς) < c1) :
    (-(ς * p (Qc q e0) * q e0) * ZZ p q ς (yy q ς e0) +
        (q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) * ZZ p q ς (yy q ς e0) -
          NN p q ς (yy q ς e0) (Qc q e0) *
            (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0)))) /
        ZZ p q ς (yy q ς e0) ^ 2 < 0 := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hqn : ∀ e, 0 ≤ q e := fun e => (q_pos hc1 hlo e).le
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hL2 : 0 ≤ L2 := by
    have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
  have hΩ0 : 0 ≤ Ω := (integral_nonneg fun t => abs_nonneg (s2 t)).trans hΩ
  -- ratio bound
  have hg0 : ∀ t, 0 ≤ |s2 t| := fun t => abs_nonneg _
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp hg0 hs2i.abs hΩ hb
  have hxθ : |yy q ς e0 - Qc q e0| / ς = |e0| := by
    rw [← abs_of_pos hς, ← abs_div, abs_of_pos hς, yy_sub hς e0]
  set x := yy q ς e0
  set θ := Qc q e0
  set w : ℝ → ℝ := fun t => p t * q ((x - t) / ς) with hw
  have hwc : Continuous w := hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have hw0 : ∀ t, 0 ≤ w t := fun t => mul_nonneg (hp t).le (hqn _)
  have hwi : Integrable w := pq_int hpi hqc hc1 hlo hhi x
  set K0 := p θ * c2 * exp (Ω + |x - θ| / ς) with hK0
  have hK0pos : 0 < K0 := mul_pos (mul_pos (hp θ) hc2) (exp_pos _)
  set a := 1 / ς - S with ha
  have ha_ge : 3 / (4 * ς) ≤ a := by
    rw [ha]
    have : S ≤ 1 / (4 * ς) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : 1 / ς - 1 / (4 * ς) = 3 / (4 * ς) := by field_simp; ring
    linarith
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hwle : ∀ t, w t ≤ K0 * exp (-(a * |t - θ|)) := fun t =>
    w_le hp hhi hrat hς hc2.le hqn x θ t
  have hwK : ∀ t, w t ≤ K0 := fun t =>
    (hwle t).trans (mul_le_of_le_one_right hK0pos.le (exp_le_one_iff.2 (by
      have := mul_nonneg hapos.le (abs_nonneg (t - θ)); linarith)))
  obtain ⟨hdw, hD1⟩ := int_absw hapos hK0pos.le hwc hw0 hwle
  obtain ⟨hs2a, hD2⟩ := int_s2w hwc hw0 hwK hs2i hΩ
  have hs2w : Integrable (fun t => s2 t * w t) :=
    hs2i.mul_bdd hwc.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 t)]; exact hwK t)
  have hcov := cov_generic hwc hw0 hwi hs1 hs2w hdw
  -- identify the pieces
  have hAA : AA p' q ς x θ = ∫ t in Iic θ, (s1 t + s2 t) * w t := by
    unfold AA; congr 1; funext t; rw [hp']; simp only [hw]; ring
  have hBB : BB p' q ς x θ = ∫ t in Ioi θ, (s1 t + s2 t) * w t := by
    unfold BB; congr 1; funext t; rw [hp']; simp only [hw]; ring
  have hNN : NN p q ς x θ = ∫ t in Iic θ, w t := rfl
  have hZZ : ZZ p q ς x = ∫ t, w t := rfl
  rw [hNN, hZZ]
  rw [← hAA, ← hBB] at hcov
  set Z := ∫ t, w t
  set X := AA p' q ς x θ * Z - (∫ t in Iic θ, w t) * (AA p' q ς x θ + BB p' q ς x θ)
  have hZpos : 0 < Z := by
    refine (integral_pos_iff_support_of_nonneg hw0 hwi).2 ?_
    have : Function.support w = univ := by
      ext t
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (mul_pos (hp t) (q_pos hc1 hlo _)).ne'
    rw [this]; simp
  -- bound on X
  have h8 : 8 * K0 / a ^ 2 ≤ K0 * (15 * ς ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have : (3 / (4 * ς)) ^ 2 ≤ a ^ 2 := by gcongr
    have e : (3 / (4 * ς)) ^ 2 * ς ^ 2 = 9 / 16 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ K0 * 15 * ς ^ 2)]
  have hXb : |X| ≤ Z * (K0 * (15 * L2 * ς ^ 2 + Ω)) := by
    refine hcov.trans (mul_le_mul_of_nonneg_left ?_ hZpos.le)
    have := mul_le_mul_of_nonneg_left (hD1.trans h8) hL2
    nlinarith
  -- conclude
  rw [div_neg_iff]; right
  refine ⟨?_, by positivity⟩
  have hqe : c1 * exp (-|e0|) ≤ q e0 := hlo e0
  have hqe2 : q e0 ≤ c2 := q_le hc1 hlo hhi e0
  have hX : (q e0 + ς) * X ≤ (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by
    calc (q e0 + ς) * X ≤ (q e0 + ς) * |X| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [hqn e0])
      _ ≤ (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by
          apply mul_le_mul (by linarith) hXb (abs_nonneg _) (by linarith)
  -- key numeric inequality
  have hK0e : K0 = p θ * c2 * exp (Ω + |e0|) := by rw [hK0, hxθ]
  have hkey : (c2 + ς) * (K0 * (15 * L2 * ς ^ 2 + Ω)) < ς * p θ * (c1 * exp (-|e0|)) := by
    rw [hK0e]
    have hpθ := hp θ
    have h1 := mul_lt_mul_of_pos_right hcond (by positivity : 0 < ς * p θ * exp (-|e0|))
    have e1 : exp (Ω + 2 * |e0|) * exp (-|e0|) = exp (Ω + |e0|) := by
      rw [← exp_add]; ring_nf
    have e2 : (c2 + ς) * c2 * exp (Ω + 2 * |e0|) * (15 * L2 * ς + Ω / ς) *
        (ς * p θ * exp (-|e0|)) =
        (c2 + ς) * (p θ * c2 * (exp (Ω + 2 * |e0|) * exp (-|e0|)) * (15 * L2 * ς ^ 2 + Ω)) := by
      field_simp
    rw [e2, e1] at h1
    linarith
  have hpq : ς * p θ * (c1 * exp (-|e0|)) * Z ≤ ς * p θ * q e0 * Z := by
    apply mul_le_mul_of_nonneg_right _ hZpos.le
    exact mul_le_mul_of_nonneg_left hqe (mul_nonneg hς.le (hp θ).le)
  have h3 := mul_lt_mul_of_pos_right hkey hZpos
  have e3 : (c2 + ς) * (K0 * (15 * L2 * ς ^ 2 + Ω)) * Z =
      (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by ring
  rw [e3] at h3
  have e4 : -(ς * p θ * q e0) * Z = -(ς * p θ * q e0 * Z) := by ring
  rw [e4]
  linarith

include hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς in
/-- The Laplacian belief is strictly decreasing on `[-E0, E0]`. -/
theorem belief_strictAnti (E0 : ℝ)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1) :
    StrictAntiOn (fun e => NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e)) (Icc (-E0) E0) := by
  have hg0 : ∀ t, 0 ≤ |s2 t| := fun t => abs_nonneg _
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hd := fun e => hasDerivAt_belief hpi hp hpd hpP hg0 hs2i.abs hb hqd hq'b hς hc1 hlo hhi hqi e
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · exact fun e _ => (hd e).continuousAt.continuousWithinAt
  · intro e he
    rw [interior_Icc] at he
    rw [(hd e).deriv]
    refine belief_deriv_neg hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς e
      (lt_of_le_of_lt ?_ hcond)
    have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
    have hL2 : 0 ≤ L2 := by
      have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
    have hΩ0 : 0 ≤ Ω := (integral_nonneg fun t => abs_nonneg (s2 t)).trans hΩ
    have hle : |e| ≤ E0 := abs_le.2 ⟨he.1.le, he.2.le⟩
    gcongr

end neg

end

end ReputationExit.QS


/-!
# QS3: crude dominance of the Laplacian belief outside a window, and single crossing in `e`.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

section dom

variable {p p' s1 s2 q q' : ℝ → ℝ} {Q' ς c1 c2 S P L2 Ω : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hp' : ∀ t, p' t = p t * (s1 t + s2 t))
  (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
  (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q) (hSς : S * ς ≤ 1 / 4)

/-- The constant of the crude dominance bound. -/
def K1 (c1 c2 Ω : ℝ) : ℝ := 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4)

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
lemma ZZ_lower (x θ : ℝ) :
    2 * ς * c1 * (p θ * exp (-(S * |x - θ| + Ω))) / (c2 / c1 * exp (5 / 4 + Ω)) ≤ ZZ p q ς x := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  have hsup := sup_le_ZZ hp hpi hqc hc1 hlo hhi hrat hς hS0 hSς x x
  simp only [sub_self, zero_div] at hsup
  have hq0 : c1 ≤ q 0 := by have := hlo 0; simpa using this
  have hpx : p θ * exp (-(S * |x - θ| + Ω)) ≤ p x := by
    have h := hrat θ x
    rw [abs_sub_comm] at h
    calc p θ * exp (-(S * |x - θ| + Ω)) ≤ p x * exp (S * |x - θ| + Ω) * exp (-(S * |x - θ| + Ω)) :=
          mul_le_mul_of_nonneg_right h (exp_pos _).le
      _ = p x := by rw [mul_assoc, ← exp_add]; simp
  have hK : 0 < c2 / c1 * exp (5 / 4 + Ω) := by positivity
  rw [div_le_iff₀ hK]
  have h1 : c1 * (p θ * exp (-(S * |x - θ| + Ω))) ≤ p x * q 0 := by
    have := (hp x).le
    calc c1 * (p θ * exp (-(S * |x - θ| + Ω))) ≤ q 0 * p x :=
          mul_le_mul hq0 hpx (by have := hp θ; positivity) (by linarith)
      _ = p x * q 0 := by ring
  have h2 := mul_le_mul_of_nonneg_left (h1.trans hsup) (by positivity : (0:ℝ) ≤ 2 * ς)
  have e : 2 * ς * (c2 / c1 * exp (5 / 4 + Ω) / (2 * ς) * ZZ p q ς x) =
      ZZ p q ς x * (c2 / c1 * exp (5 / 4 + Ω)) := by field_simp
  rw [e] at h2
  linarith

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
/-- For `e ≤ 0` the belief is close to one. -/
lemma belief_lower (e : ℝ) (he : e ≤ 0) :
    1 - K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) ≤
      NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e) := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  set x := yy q ς e
  set θ := Qc q e
  have hxθ : (x - θ) / ς = e := yy_sub hς e
  have hxθ' : x - θ = ς * e := by field_simp at hxθ; linarith
  have hle : x ≤ θ := by nlinarith
  have hU := UU_le hp hpi hqc hc1 hlo hhi hrat hς hSς hle
  have hZ := ZZ_lower hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς x θ
  have hsplit : NN p q ς x θ + UU p q ς x θ = ZZ p q ς x :=
    intervalIntegral.integral_Iic_add_Ioi (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (pq_int hpi hqc hc1 hlo hhi x).integrableOn
  have hpθ := hp θ
  have hZpos : 0 < ZZ p q ς x := lt_of_lt_of_le (by positivity) hZ
  have he' : |e| = -e := abs_of_nonpos he
  have h1 : (θ - x) / ς = |e| := by rw [he']; field_simp; linarith
  have h2 : |x - θ| = ς * |e| := by rw [hxθ', abs_mul, abs_of_pos hς]
  rw [h1] at hU
  rw [h2] at hZ
  -- U / Z ≤ K1 e^{-3|e|/4}
  have hUZ : UU p q ς x θ ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) * ZZ p q ς x := by
    refine hU.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by unfold K1; positivity))
    unfold K1
    have hSe : S * (ς * |e|) ≤ 1 / 4 * |e| := by
      have := mul_le_mul_of_nonneg_right hSς (abs_nonneg e); nlinarith
    have hexp : exp (-|e|) ≤ exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω := by
      rw [← exp_add, ← exp_add]; apply exp_le_exp.2; linarith
    have hc1' := hc1
    rw [show 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4) * exp (-(3 / 4 * |e|)) *
        (2 * ς * c1 * (p θ * exp (-(S * (ς * |e|) + Ω))) / (c2 / c1 * exp (5 / 4 + Ω))) =
        4 / 3 * ς * (p θ * exp Ω * c2 * (exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω))
        by
          have h3 : exp (3 * Ω + 5 / 4) = exp Ω * exp Ω * exp (5 / 4 + Ω) := by
            rw [← exp_add, ← exp_add]; ring_nf
          rw [h3]; field_simp; norm_num]
    gcongr
  rw [le_div_iff₀ hZpos]
  nlinarith

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
/-- For `e ≥ 0` the belief is close to zero. -/
lemma belief_upper (e : ℝ) (he : 0 ≤ e) :
    NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e) ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  set x := yy q ς e
  set θ := Qc q e
  have hxθ : (x - θ) / ς = e := yy_sub hς e
  have hxθ' : x - θ = ς * e := by field_simp at hxθ; linarith
  have hle : θ ≤ x := by nlinarith
  have hN := NN_le hp hpi hqc hc1 hlo hhi hrat hς hSς hle
  have hZ := ZZ_lower hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς x θ
  have hpθ := hp θ
  have hZpos : 0 < ZZ p q ς x := lt_of_lt_of_le (by positivity) hZ
  have he' : |e| = e := abs_of_nonneg he
  have h2 : |x - θ| = ς * |e| := by rw [hxθ', abs_mul, abs_of_pos hς]
  rw [hxθ, ← he'] at hN
  rw [h2] at hZ
  have hNZ : NN p q ς x θ ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) * ZZ p q ς x := by
    refine hN.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by unfold K1; positivity))
    unfold K1
    have hSe : S * (ς * |e|) ≤ 1 / 4 * |e| := by
      have := mul_le_mul_of_nonneg_right hSς (abs_nonneg e); nlinarith
    have hexp : exp (-|e|) ≤ exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω := by
      rw [← exp_add, ← exp_add]; apply exp_le_exp.2; linarith
    rw [show 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4) * exp (-(3 / 4 * |e|)) *
        (2 * ς * c1 * (p θ * exp (-(S * (ς * |e|) + Ω))) / (c2 / c1 * exp (5 / 4 + Ω))) =
        4 / 3 * ς * (p θ * exp Ω * c2 * (exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω))
        by
          have h3 : exp (3 * Ω + 5 / 4) = exp Ω * exp Ω * exp (5 / 4 + Ω) := by
            rw [← exp_add, ← exp_add]; ring_nf
          rw [h3]; field_simp; norm_num]
    gcongr
  rw [div_le_iff₀ hZpos]
  linarith

/-- Single crossing in `e` from strict decrease on a window and dominance outside it. -/
lemma crossing_e {H : ℝ → ℝ} {E0 ℓ : ℝ} (hE0 : 0 ≤ E0) (hc : Continuous H)
    (hanti : StrictAntiOn H (Icc (-E0) E0)) (hL : ∀ e ≤ -E0, ℓ < H e) (hR : ∀ e, E0 ≤ e → H e < ℓ) :
    ∃ es, (∀ e < es, ℓ < H e) ∧ (∀ e, es < e → H e < ℓ) := by
  have h1 := hL (-E0) le_rfl
  have h2 := hR E0 le_rfl
  obtain ⟨es, hes, hHe⟩ := intermediate_value_Icc' (show -E0 ≤ E0 by linarith) hc.continuousOn
    ⟨h2.le, h1.le⟩
  refine ⟨es, fun e he => ?_, fun e he => ?_⟩
  · by_cases h : e ≤ -E0
    · exact hL e h
    · push_neg at h
      have := hanti ⟨h.le, by linarith [hes.2]⟩ hes he
      linarith
  · by_cases h : E0 ≤ e
    · exact hR e h
    · push_neg at h
      have := hanti hes ⟨by linarith [hes.1], h.le⟩ he
      linarith

end dom

end

end ReputationExit.QS


/-!
# QS4: quantitative single crossing of the cutoff gain in the regime game.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

lemma attack_cutoff' (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

lemma Qc_mono {q : ℝ → ℝ} (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) : Monotone (Qc q) := by
  intro a b hab
  have h := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := q) (a := a) (b := b)
    hqi.integrableOn hqi.integrableOn
  have : 0 ≤ ∫ u in a..b, q u := intervalIntegral.integral_nonneg hab (fun u _ => hq0 u)
  unfold Qc; linarith

lemma Qc_le {q : ℝ → ℝ} (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∫ e, q e = 1) (e : ℝ) :
    Qc q e ≤ 1 := by
  rw [← hq1]; exact setIntegral_le_integral hqi (Eventually.of_forall hq0)

lemma Qc_nonneg' {q : ℝ → ℝ} (hq0 : ∀ e, 0 ≤ q e) (e : ℝ) : 0 ≤ Qc q e :=
  setIntegral_nonneg measurableSet_Iic fun u _ => hq0 u

lemma yy_strictMono {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) :
    StrictMono (yy q ς) := by
  intro a b hab
  unfold yy
  have := Qc_mono hqi hq0 hab.le
  nlinarith

lemma yy_surj {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (hqc : Continuous q) (hqi : Integrable q)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∫ e, q e = 1) (y : ℝ) : ∃ e, yy q ς e = y := by
  have hc : Continuous (yy q ς) :=
    continuous_iff_continuousAt.2 fun e => (yy_hasDerivAt (ς := ς) hqc hqi e).continuousAt
  have h1 : yy q ς ((y - 1) / ς) ≤ y := by
    unfold yy; have := Qc_le hqi hq0 hq1 ((y - 1) / ς); field_simp; linarith
  have h2 : y ≤ yy q ς (y / ς) := by
    unfold yy; have := Qc_nonneg' hq0 (y / ς); field_simp; linarith
  have hle : (y - 1) / ς ≤ y / ς := div_le_div_of_nonneg_right (by linarith) hς.le
  obtain ⟨e, -, he⟩ := intermediate_value_Icc hle hc.continuousOn ⟨h1, h2⟩
  exact ⟨e, he⟩

/-- The regime-change threshold of the cutoff `y(e)` is `Q(e)`. -/
lemma theta_yy (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqi : Integrable G.q)
    (hq0 : ∀ e, 0 ≤ G.q e) (θh : ℝ → ℝ)
    (hθh : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x) (e : ℝ) :
    θh (yy G.q ς e) = Qc G.q e := by
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h := (hθh (yy G.q ς e) (θh (yy G.q ς e))).2 le_rfl
    rw [attack_cutoff' G hς] at h
    have hyy : yy G.q ς e = Qc G.q e + ς * e := rfl
    have : (yy G.q ς e - θh (yy G.q ς e)) / ς ≤ e := by
      rw [div_le_iff₀ hς]; linarith
    have := Qc_mono hqi hq0 this
    linarith
  · refine (hθh (yy G.q ς e) (Qc G.q e)).1 ?_
    rw [attack_cutoff' G hς, yy_sub hς]

lemma cdf_eq' (G : RegimeGame) (ς x θ : ℝ) :
    G.condCdfTheta ς x θ = NN G.p G.q ς x θ / ZZ G.p G.q ς x := by
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity NN ZZ
  rw [integral_div]
  rfl

section main

variable {p' s1 s2 q' : ℝ → ℝ} {Q' c1 c2 S P L2 Ω : ℝ}

/-- **Quantitative single crossing of the cutoff gain.** -/
theorem single_crossing_quant (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hpd : ∀ t, HasDerivAt G.p (p' t) t) (hpP : ∀ t, G.p t ≤ P)
    (hp' : ∀ t, p' t = G.p t * (s1 t + s2 t))
    (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
    (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
    (hqd : ∀ e, HasDerivAt G.q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q')
    (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ G.q e) (hhi : ∀ e, G.q e ≤ c2 * exp (-|e|))
    (hSς : S * ς ≤ 1 / 4) {E0 : ℝ} (hE0 : 0 ≤ E0)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1)
    {c : ℝ} (hc : 0 < c)
    (hlev1 : K1 c1 c2 Ω * exp (-(3 / 4 * E0)) < c / (1 + c))
    (hlev2 : c / (1 + c) < 1 - K1 c1 c2 Ω * exp (-(3 / 4 * E0))) :
    ∃ xs : ℝ, (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by
  obtain ⟨hqc, -, hqpos, hppos, -, -, hqi, hq1, hpi, -⟩ := id hA3
  have hq0 : ∀ e, 0 ≤ G.q e := fun e => (hqpos e).le
  obtain ⟨θh, -, hθh⟩ := ReputationExit.cutoff_threshold G hς hqpos hqi hq1
  obtain ⟨hgform, -⟩ := ReputationExit.gain_cutoff_monotone G hς hA3 θh hθh
  set H : ℝ → ℝ := fun e => NN G.p G.q ς (yy G.q ς e) (Qc G.q e) / ZZ G.p G.q ς (yy G.q ς e)
    with hH
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * G.p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hppos t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hppos t).le
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun e =>
    (hasDerivAt_belief hpi hppos hpd hpP (fun t => abs_nonneg (s2 t)) hs2i.abs hb hqd hq'b hς hc1
      hlo hhi hqi e).continuousAt
  have hanti := belief_strictAnti hpi hppos hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi
    hSς E0 hcond
  have hexp : ∀ e, E0 ≤ |e| → K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) ≤ K1 c1 c2 Ω * exp (-(3 / 4 * E0)) := by
    intro e he
    apply mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by unfold K1; positivity)
  have hL : ∀ e ≤ -E0, c / (1 + c) < H e := by
    intro e he
    have h1 := belief_lower hpi hppos hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς e (by linarith)
    have h2 := hexp e (by rw [abs_of_nonpos (by linarith)]; linarith)
    simp only [hH]; linarith
  have hR : ∀ e, E0 ≤ e → H e < c / (1 + c) := by
    intro e he
    have h1 := belief_upper hpi hppos hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς e (by linarith)
    have h2 := hexp e (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp only [hH]; linarith
  obtain ⟨es, hlt, hgt⟩ := crossing_e hE0 hHc hanti hL hR
  have hgain : ∀ e, G.gain ς c (RegimeGame.cutoff (yy G.q ς e)).1 (yy G.q ς e) =
      (1 + c) * (H e - c / (1 + c)) := by
    intro e
    rw [hgform, theta_yy G hς hqi hq0 θh hθh, cdf_eq']
    simp only [hH]; field_simp
  have hmono := yy_strictMono (q := G.q) hς hqi hq0
  refine ⟨yy G.q ς es, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨e, rfl⟩ := yy_surj hς hqc hqi hq0 hq1 y
    rw [hgain]
    have := hlt e (hmono.lt_iff_lt.1 hy)
    have : 0 < H e - c / (1 + c) := by linarith
    positivity
  · obtain ⟨e, rfl⟩ := yy_surj hς hqc hqi hq0 hq1 y
    rw [hgain]
    have := hgt e (hmono.lt_iff_lt.1 hy)
    have : H e - c / (1 + c) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by linarith) this

end main

end

end ReputationExit.QS


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) (p' s1 s2 q' : ℝ → ℝ) (Q' c1 c2 S P L2 Ω ς E0 c : ℝ)
    (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hpd : ∀ t, HasDerivAt G.p (p' t) t) (hpP : ∀ t, G.p t ≤ P)
    (hp' : ∀ t, p' t = G.p t * (s1 t + s2 t))
    (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
    (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
    (hqd : ∀ e, HasDerivAt G.q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q')
    (hc1 : 0 < c1) (hlo : ∀ e, c1 * Real.exp (-|e|) ≤ G.q e)
    (hhi : ∀ e, G.q e ≤ c2 * Real.exp (-|e|))
    (hSς : S * ς ≤ 1 / 4) (hE0 : 0 ≤ E0)
    (hcond : (c2 + ς) * c2 * Real.exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1)
    (hc : 0 < c)
    (hlev1 : 2 / 3 * (c2 / c1) ^ 2 * Real.exp (3 * Ω + 5 / 4) * Real.exp (-(3 / 4 * E0)) < c / (1 + c))
    (hlev2 : c / (1 + c) < 1 - 2 / 3 * (c2 / c1) ^ 2 * Real.exp (3 * Ω + 5 / 4) * Real.exp (-(3 / 4 * E0))) :
    ∃ xs : ℝ, (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) :=
  ReputationExit.QS.single_crossing_quant G hς hA3 hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hc1 hlo hhi hSς hE0 hcond hc hlev1 hlev2
