-- Prove2me | solution 1 for VSPSqrt.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:22:02.549411+00:00
-- url     : https://prove2.me/submissions/24fe089b-4753-4e5d-b18b-c0d8fda8e7e9

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Lemma21Aux

open VSPSqrt

lemma measurable_symOfRaw (n : ℕ) : Measurable (symOfRaw n) := by
  change Measurable (fun g : Fin n → Fin n → ℝ => fun i j => symOfRaw n g i j)
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  by_cases hij : i = j
  · simp only [symOfRaw, hij, if_true]
    exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply j))
  · by_cases hlt : i < j
    · simp only [symOfRaw, hij, hlt, if_false, if_true]
      exact (measurable_pi_apply j).comp (measurable_pi_apply i)
    · simp only [symOfRaw, hij, hlt, if_false]
      exact (measurable_pi_apply i).comp (measurable_pi_apply j)

instance isProbabilityMeasure_goe (n : ℕ) : IsProbabilityMeasure (goe n) :=
  Measure.isProbabilityMeasure_map (measurable_symOfRaw n).aemeasurable

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance isProbabilityMeasure_gaussPair (n : ℕ) : IsProbabilityMeasure (gaussPair n) := by
  unfold gaussPair gaussVec; infer_instance

variable {n d : ℕ} (T : RectPartition (Vec n) (Mat n) d)

lemma cellOf_spec (p : Vec n × Mat n) :
    p.1 ∈ T.A (cellOf T p) ∧ p.2 ∈ T.B (cellOf T p) :=
  (T.existsUnique p.1 p.2).exists.choose_spec

lemma preimage_cellOf (i : Fin T.m) : cellOf T ⁻¹' {i} = T.A i ×ˢ T.B i := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
  constructor
  · rintro rfl; exact cellOf_spec T p
  · intro h; exact (T.existsUnique p.1 p.2).unique (cellOf_spec T p) h

lemma measurable_cellOf : Measurable (cellOf T) :=
  measurable_to_countable' fun i => by
    rw [preimage_cellOf]; exact (T.measurableSet_A i).prod (T.measurableSet_B i)

/-- The surprise of the `i`-th cell. -/
noncomputable def s (i : Fin T.m) : ℝ :=
  Real.log (1 / (gaussVec n (T.A i)).toReal) + Real.log (1 / (goe n (T.B i)).toReal)

lemma surprise_eq (p : Vec n × Mat n) : surprise n T p = s T (cellOf T p) := rfl

lemma log_one_div_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : 0 ≤ Real.log (1 / a) := by
  rw [one_div, Real.log_inv]; linarith [Real.log_nonpos h0 h1]

lemma toReal_le_one {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (A : Set α) : (μ A).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := A))

lemma s_nonneg (i : Fin T.m) : 0 ≤ s T i :=
  add_nonneg (log_one_div_nonneg ENNReal.toReal_nonneg (toReal_le_one _ _))
    (log_one_div_nonneg ENNReal.toReal_nonneg (toReal_le_one _ _))

lemma cell_eq (i : Fin T.m) :
    gaussPair n (T.A i ×ˢ T.B i) = gaussVec n (T.A i) * goe n (T.B i) := by
  rw [gaussPair, Measure.prod_prod]

lemma cell_le (i : Fin T.m) :
    gaussPair n (T.A i ×ˢ T.B i) ≤ ENNReal.ofReal (Real.exp (-s T i)) := by
  rw [cell_eq, s]
  have ha : gaussVec n (T.A i) = ENNReal.ofReal (gaussVec n (T.A i)).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hb : goe n (T.B i) = ENNReal.ofReal (goe n (T.B i)).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  generalize (gaussVec n (T.A i)).toReal = a at ha
  generalize (goe n (T.B i)).toReal = b at hb
  rw [ha, hb]
  rcases le_or_gt a 0 with ha0 | ha0
  · rw [ENNReal.ofReal_of_nonpos ha0, zero_mul]; exact bot_le
  rcases le_or_gt b 0 with hb0 | hb0
  · rw [ENNReal.ofReal_of_nonpos hb0, mul_zero]; exact bot_le
  rw [← ENNReal.ofReal_mul ha0.le]
  apply le_of_eq; congr 1
  rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_add, neg_neg, neg_neg, Real.exp_add,
    Real.exp_log ha0, Real.exp_log hb0]

lemma exp_neg_dlog (d : ℕ) (v : ℝ) :
    Real.exp (-((d : ℝ) * Real.log 2 + v)) = (2 ^ d : ℝ)⁻¹ * Real.exp (-v) := by
  rw [neg_add, Real.exp_add, Real.exp_neg ((d : ℝ) * Real.log 2), Real.exp_nat_mul,
    Real.exp_log (by norm_num)]

/-- Summing a bound over the at most `2^d` cells. -/
lemma sum_cells_le (t : ℝ) (ht : 0 ≤ t) (I : Finset (Fin T.m)) :
    ∑ _i ∈ I, ENNReal.ofReal ((2 ^ d : ℝ)⁻¹ * t) ≤ ENNReal.ofReal t := by
  rw [Finset.sum_const, ← ENNReal.ofReal_nsmul]
  apply ENNReal.ofReal_le_ofReal
  rw [nsmul_eq_mul, ← mul_assoc]
  have hcard : (I.card : ℝ) ≤ 2 ^ d := by
    have h1 : I.card ≤ T.m := (Finset.card_le_univ I).trans (by simp)
    exact_mod_cast h1.trans T.card_le
  have h2 : (I.card : ℝ) * (2 ^ d : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hcard
  nlinarith

lemma part1 (v : ℝ) :
    gaussPair n {p | (d : ℝ) * Real.log 2 + v < surprise n T p} ≤
      ENNReal.ofReal (Real.exp (-v)) := by
  classical
  set I : Finset (Fin T.m) := Finset.univ.filter fun i => (d : ℝ) * Real.log 2 + v < s T i
  have hsub : {p | (d : ℝ) * Real.log 2 + v < surprise n T p} ⊆
      ⋃ i ∈ I, T.A i ×ˢ T.B i := by
    intro p hp
    simp only [Set.mem_ofPred_eq, surprise_eq] at hp
    refine Set.mem_biUnion (x := cellOf T p) (by simp [I, hp]) ?_
    exact cellOf_spec T p
  calc gaussPair n {p | (d : ℝ) * Real.log 2 + v < surprise n T p}
      ≤ gaussPair n (⋃ i ∈ I, T.A i ×ˢ T.B i) := measure_mono hsub
    _ ≤ ∑ i ∈ I, gaussPair n (T.A i ×ˢ T.B i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal ((2 ^ d : ℝ)⁻¹ * Real.exp (-v)) := by
        refine Finset.sum_le_sum fun i hi => (cell_le T i).trans ?_
        apply ENNReal.ofReal_le_ofReal
        rw [← exp_neg_dlog]
        apply Real.exp_le_exp.mpr
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        linarith
    _ ≤ ENNReal.ofReal (Real.exp (-v)) := sum_cells_le T _ (Real.exp_pos _).le _

/-- `x^q e^{-x} ≤ q^q` for `x ≥ 0`, `q > 0`. -/
lemma rpow_mul_exp_neg_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ q * Real.exp (-x) ≤ q ^ q := by
  have h1 : x / q ≤ Real.exp (x / q - 1) := by linarith [Real.add_one_le_exp (x / q - 1)]
  have h2 : (x / q) ^ q ≤ Real.exp (x / q - 1) ^ q :=
    Real.rpow_le_rpow (div_nonneg hx hq.le) h1 hq.le
  rw [← Real.exp_mul, sub_mul, div_mul_cancel₀ _ hq.ne', one_mul,
    Real.div_rpow hx hq.le] at h2
  have hqq : 0 < q ^ q := Real.rpow_pos_of_pos hq q
  rw [div_le_iff₀ hqq] at h2
  calc x ^ q * Real.exp (-x) ≤ Real.exp (x - q) * q ^ q * Real.exp (-x) := by
        gcongr
    _ = q ^ q * Real.exp (-q) := by
        rw [mul_comm (Real.exp (x - q)), mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ q ^ q * 1 := by
        gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
    _ = q ^ q := mul_one _

/-- The excess of the surprise over `d log 2`. -/
noncomputable def e (i : Fin T.m) : ℝ := max (s T i - (d : ℝ) * Real.log 2) 0

lemma e_nonneg (i : Fin T.m) : 0 ≤ e T i := le_max_right _ _

lemma cell_term_le (q : ℝ) (hq : 0 < q) (i : Fin T.m) :
    ENNReal.ofReal (e T i ^ q) * gaussPair n (T.A i ×ˢ T.B i) ≤
      ENNReal.ofReal ((2 ^ d : ℝ)⁻¹ * q ^ q) := by
  calc ENNReal.ofReal (e T i ^ q) * gaussPair n (T.A i ×ˢ T.B i)
      ≤ ENNReal.ofReal (e T i ^ q) * ENNReal.ofReal (Real.exp (-s T i)) := by
        gcongr; exact cell_le T i
    _ = ENNReal.ofReal (e T i ^ q * Real.exp (-s T i)) :=
        (ENNReal.ofReal_mul (Real.rpow_nonneg (e_nonneg T i) q)).symm
    _ ≤ ENNReal.ofReal ((2 ^ d : ℝ)⁻¹ * q ^ q) := by
        apply ENNReal.ofReal_le_ofReal
        by_cases h : s T i - (d : ℝ) * Real.log 2 ≤ 0
        · have : e T i = 0 := max_eq_right h
          rw [this, Real.zero_rpow hq.ne', zero_mul]; positivity
        · push Not at h
          have he : e T i = s T i - (d : ℝ) * Real.log 2 := max_eq_left h.le
          have hs : s T i = (d : ℝ) * Real.log 2 + e T i := by linarith
          rw [hs, exp_neg_dlog]
          have := rpow_mul_exp_neg_le (e_nonneg T i) hq
          have h2 : (0 : ℝ) ≤ (2 ^ d : ℝ)⁻¹ := by positivity
          calc e T i ^ q * ((2 ^ d : ℝ)⁻¹ * Real.exp (-e T i))
              = (2 ^ d : ℝ)⁻¹ * (e T i ^ q * Real.exp (-e T i)) := by ring
            _ ≤ (2 ^ d : ℝ)⁻¹ * q ^ q := mul_le_mul_of_nonneg_left this h2

lemma lintegral_cellOf (G : Fin T.m → ℝ≥0∞) :
    ∫⁻ p, G (cellOf T p) ∂gaussPair n = ∑ i, G i * gaussPair n (T.A i ×ˢ T.B i) := by
  rw [← lintegral_map (Measurable.of_discrete) (measurable_cellOf T), lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply (measurable_cellOf T) (measurableSet_singleton i), preimage_cellOf]

lemma eLpNorm_excess_le (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (fun p => e T (cellOf T p)) (ENNReal.ofReal q) (gaussPair n) ≤
      ENNReal.ofReal q := by
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  have hint : ∫⁻ p, ‖e T (cellOf T p)‖ₑ ^ q ∂gaussPair n ≤ ENNReal.ofReal (q ^ q) := by
    have hfun : (fun p => ‖e T (cellOf T p)‖ₑ ^ q) =
        fun p => (fun i => ENNReal.ofReal (e T i ^ q)) (cellOf T p) := by
      funext p
      rw [Real.enorm_eq_ofReal (e_nonneg T _), ENNReal.ofReal_rpow_of_nonneg (e_nonneg T _) hq0.le]
    rw [show (∫⁻ p, ‖e T (cellOf T p)‖ₑ ^ q ∂gaussPair n) =
        ∑ i, ENNReal.ofReal (e T i ^ q) * gaussPair n (T.A i ×ˢ T.B i) from by
      rw [hfun]; exact lintegral_cellOf T (fun i => ENNReal.ofReal (e T i ^ q))]
    calc ∑ i, ENNReal.ofReal (e T i ^ q) * gaussPair n (T.A i ×ˢ T.B i)
        ≤ ∑ _i : Fin T.m, ENNReal.ofReal ((2 ^ d : ℝ)⁻¹ * q ^ q) :=
          Finset.sum_le_sum fun i _ => cell_term_le T q hq0 i
      _ ≤ ENNReal.ofReal (q ^ q) := sum_cells_le T _ (Real.rpow_nonneg hq0.le q) _
  calc (∫⁻ p, ‖e T (cellOf T p)‖ₑ ^ q ∂gaussPair n) ^ (1 / q)
      ≤ (ENNReal.ofReal (q ^ q)) ^ (1 / q) := ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal q := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hq0.le q) (by positivity), one_div,
          Real.rpow_rpow_inv hq0.le hq0.ne']

lemma part2 (u q : ℝ) (hu : 0 ≤ u) (hq : 1 ≤ q) :
    eLpNorm (fun p => surprise n T p + u) (ENNReal.ofReal q) (gaussPair n) ≤
      ENNReal.ofReal ((d : ℝ) * Real.log 2 + u + q) := by
  have hc : 0 ≤ (d : ℝ) * Real.log 2 + u := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hmono : eLpNorm (fun p => surprise n T p + u) (ENNReal.ofReal q) (gaussPair n) ≤
      eLpNorm (fun p => ((d : ℝ) * Real.log 2 + u) + e T (cellOf T p))
        (ENNReal.ofReal q) (gaussPair n) := by
    apply eLpNorm_mono
    intro p
    rw [surprise_eq]
    have h0 := s_nonneg T (cellOf T p)
    have h1 := e_nonneg T (cellOf T p)
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    have : s T (cellOf T p) - (d : ℝ) * Real.log 2 ≤ e T (cellOf T p) := le_max_left _ _
    linarith
  have hmeas : AEStronglyMeasurable (fun p => e T (cellOf T p)) (gaussPair n) :=
    ((Measurable.of_discrete (f := e T)).comp (measurable_cellOf T)).aestronglyMeasurable
  refine hmono.trans ((eLpNorm_add_le aestronglyMeasurable_const hmeas hq1).trans ?_)
  rw [eLpNorm_const _ (by simp; linarith) (IsProbabilityMeasure.ne_zero _), measure_univ,
    ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal hc, ENNReal.ofReal_add hc (by linarith)]
  gcongr
  exact eLpNorm_excess_le T q hq

end VSPSqrt.Lemma21Aux

open VSPSqrt in
theorem solution (n d : ℕ) (T : RectPartition (Vec n) (Mat n) d) :
    (∀ v : ℝ, 0 ≤ v →
      gaussPair n {p | (d : ℝ) * Real.log 2 + v < surprise n T p} ≤
        ENNReal.ofReal (Real.exp (-v))) ∧
    ∀ u q : ℝ, 0 ≤ u → 1 ≤ q →
      eLpNorm (fun p => surprise n T p + u) (ENNReal.ofReal q) (gaussPair n) ≤
        ENNReal.ofReal ((d : ℝ) * Real.log 2 + u + q) :=
  ⟨fun v _ => VSPSqrt.Lemma21Aux.part1 T v,
   fun u q hu hq => VSPSqrt.Lemma21Aux.part2 T u q hu hq⟩
