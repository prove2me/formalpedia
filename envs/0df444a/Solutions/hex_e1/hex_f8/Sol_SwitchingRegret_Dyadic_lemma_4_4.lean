-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:02:36.716309+00:00
-- url     : https://prove2.me/submissions/04b9c673-a533-48ed-91e1-d503d1588b87

import Theorems.hex_20.hex_a8.Thm_SwitchingRegret_Dyadic_lemma_4_3
import Theorems.hex_30.hex_03.Thm_SwitchingRegret_Dyadic_cont_path_eq
import Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts

open MeasureTheory
open scoped ENNReal

namespace SwitchingRegret.Dyadic.L44
open SwitchingRegret.Dyadic

instance L44_uniform01_prob : IsProbabilityMeasure uniform01 :=
  ⟨by simp [uniform01, Real.volume_Ioo]⟩

instance L44_epochLaw_prob (T : ℕ) : IsProbabilityMeasure (epochLaw T) := by
  unfold epochLaw; infer_instance

def merge {T : ℕ} (xi0 : EpochSeed T) (ρ : Dyad T → ℝ) : EpochSeed T
  | .inl t => xi0 (.inl t)
  | .inr (.inl t) => xi0 (.inr (.inl t))
  | .inr (.inr (.inl t)) => xi0 (.inr (.inr (.inl t)))
  | .inr (.inr (.inr J)) => ρ J

def sel {T : ℕ} (s : SeedKey T → Set ℝ) : SeedKey T → Set ℝ
  | .inl t => s (.inl t)
  | .inr (.inl t) => s (.inr (.inl t))
  | .inr (.inr (.inl t)) => s (.inr (.inr (.inl t)))
  | .inr (.inr (.inr _)) => Set.univ

noncomputable def rateLaw (T : ℕ) : Measure (Dyad T → ℝ) := Measure.pi fun _ => uniform01

instance L44_rateLaw_prob (T : ℕ) : IsProbabilityMeasure (rateLaw T) := by
  unfold rateLaw; infer_instance

lemma merge_measurable {T : ℕ} :
    Measurable (fun p : EpochSeed T × (Dyad T → ℝ) => merge p.1 p.2) := by
  rw [measurable_pi_iff]
  rintro (t | t | t | J)
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

lemma merge_preserving (T : ℕ) :
    MeasurePreserving (fun p : EpochSeed T × (Dyad T → ℝ) => merge p.1 p.2)
      ((epochLaw T).prod (rateLaw T)) (epochLaw T) := by
  refine ⟨merge_measurable, ?_⟩
  symm
  conv_lhs => unfold epochLaw
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply merge_measurable (MeasurableSet.univ_pi hs)]
  have hset : (fun p : EpochSeed T × (Dyad T → ℝ) => merge p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (sel s)) ×ˢ (Set.univ.pi fun J => s (.inr (.inr (.inr J)))) := by
    ext ⟨xi0, ρ⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨?_, fun J => h (.inr (.inr (.inr J)))⟩
      rintro (t | t | t | J)
      · exact h (.inl t)
      · exact h (.inr (.inl t))
      · exact h (.inr (.inr (.inl t)))
      · exact Set.mem_univ _
    · rintro ⟨h1, h2⟩ (t | t | t | J)
      · exact h1 (.inl t)
      · exact h1 (.inr (.inl t))
      · exact h1 (.inr (.inr (.inl t)))
      · exact h2 J
  rw [hset, Measure.prod_prod]
  unfold epochLaw rateLaw
  rw [Measure.pi_pi, Measure.pi_pi]
  simp only [Fintype.prod_sum_type, sel, measure_univ, Finset.prod_const_one, mul_one]
  ring

/-- Per-interval exponential moment bound, eq. (34). -/
lemma factor_bound (lam v : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∫ x, Real.exp (lam * v - if x ≤ v then v else 0) ∂uniform01 ≤ Real.exp (lam ^ 2 / 2) := by
  have hfun : (fun x : ℝ => Real.exp (lam * v - if x ≤ v then v else 0)) =
      fun x => (Set.Iic v).indicator (fun _ => Real.exp (lam * v - v)) x +
        (Set.Ioi v).indicator (fun _ => Real.exp (lam * v)) x := by
    funext x
    by_cases hx : x ≤ v
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, not_le.mp hx]
  rw [hfun, integral_add, integral_indicator_const _ measurableSet_Iic,
    integral_indicator_const _ measurableSet_Ioi]
  rotate_left
  · exact (integrable_const _).indicator measurableSet_Iic
  · exact (integrable_const _).indicator measurableSet_Ioi
  have hsum : uniform01.real (Set.Iic v) + uniform01.real (Set.Ioi v) = 1 := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]; ring
  have hIic : uniform01 (Set.Iic v) = volume (Set.Iic v ∩ Set.Ioo 0 1) := by
    rw [uniform01, Measure.restrict_apply measurableSet_Iic]
  simp only [smul_eq_mul]
  set P := uniform01.real (Set.Iic v) with hP
  have hO : uniform01.real (Set.Ioi v) = 1 - P := by linarith
  rw [hO]
  rcases le_or_gt v 0 with hv | hv
  · have : P = 0 := by
      rw [hP, measureReal_def, hIic]
      have : Set.Iic v ∩ Set.Ioo (0:ℝ) 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false, not_and]; intro h1 h2; linarith
      simp [this]
    rw [this]
    have : Real.exp (lam * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have : 1 ≤ Real.exp (lam ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith
  rcases le_or_gt 1 v with hv1 | hv1
  · have : P = 1 := by
      rw [hP, measureReal_def, hIic]
      have : Set.Iic v ∩ Set.Ioo (0:ℝ) 1 = Set.Ioo 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by linarith [h.2], h⟩
      simp [this, Real.volume_Ioo]
    rw [this]
    have : Real.exp (lam * v - v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have : 1 ≤ Real.exp (lam ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith
  · have : P = v := by
      rw [hP, measureReal_def, hIic]
      have : Set.Iic v ∩ Set.Ioo (0:ℝ) 1 = Set.Ioc 0 v := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · intro h; exact ⟨h.2.1, h.1⟩
        · intro h; exact ⟨h.2, h.1, by linarith [h.2]⟩
      rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [this]
    -- e^{λv}(v e^{-v} + 1 - v) ≤ e^{λv} e^{-v²/2} ≤ e^{λ²/2}
    have he : Real.exp (lam * v - v) = Real.exp (lam * v) * Real.exp (-v) := by
      rw [← Real.exp_add]; ring_nf
    have hev : Real.exp (-v) ≤ 1 - v / 2 := by
      have h1 : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
      have hpos : 0 < Real.exp v := Real.exp_pos v
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    have hq : v * Real.exp (-v) + (1 - v) ≤ Real.exp (-(v ^ 2 / 2)) := by
      have := Real.add_one_le_exp (-(v ^ 2 / 2))
      nlinarith
    have hfin : Real.exp (lam * v) * Real.exp (-(v ^ 2 / 2)) ≤ Real.exp (lam ^ 2 / 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (lam - v)]
    have hpos := Real.exp_pos (lam * v)
    calc v * Real.exp (lam * v - v) + (1 - v) * Real.exp (lam * v)
        = Real.exp (lam * v) * (v * Real.exp (-v) + (1 - v)) := by rw [he]; ring
      _ ≤ Real.exp (lam * v) * Real.exp (-(v ^ 2 / 2)) := by gcongr
      _ ≤ _ := hfin

section main
variable {K T : ℕ} [NeZero K]

noncomputable def vv (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) (n : ℕ) (xi : EpochSeed T)
    (J : Dyad T) : ℝ :=
  alpha T * advantage ell u j tau xi J n / d K T j

noncomputable def rr (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ) (xi : EpochSeed T) : ℝ :=
  ∑ J ∈ cover T tau n u, vv ell u j tau n xi J

noncomputable def lam (m r : ℝ) : ℝ := min 1 (max 0 r / m)

noncomputable def YY (m : ℝ) (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ)
    (xi : EpochSeed T) : ℝ :=
  lam m (rr ell u j tau n xi) * rr ell u j tau n xi -
    ∑ J ∈ cover T tau n u,
      (if rateSeed xi J ≤ vv ell u j tau n xi J then vv ell u j tau n xi J else 0) -
    m * lam m (rr ell u j tau n xi) ^ 2 / 2

lemma lam_nonneg (m r : ℝ) (hm : 0 < m) : 0 ≤ lam m r :=
  le_min zero_le_one (div_nonneg (le_max_left _ _) hm.le)

lemma lam_le_one (m r : ℝ) : lam m r ≤ 1 := min_le_left _ _

lemma adv_merge (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) (xi0 : EpochSeed T)
    (ρ : Dyad T → ℝ) (J : Dyad T) (n : ℕ) :
    advantage ell u j tau (merge xi0 ρ) J n = advantage ell u j tau xi0 J n := by
  have h := fun t => (cont_path_eq ell j tau (merge xi0 ρ) xi0 (fun k => Iff.rfl)
    (fun k => rfl) t).1
  unfold advantage
  have hf : ((rounds J).filter fun t => t ≤ n ∧ (cont ell j tau (merge xi0 ρ) t).main = false) =
      (rounds J).filter fun t => t ≤ n ∧ (cont ell j tau xi0 t).main = false := by
    apply Finset.filter_congr; intro t _; rw [(h t).2]
  rw [hf]
  apply Finset.sum_congr rfl; intro t _; rw [(h t).1]

lemma vv_merge (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ) (xi0 : EpochSeed T)
    (ρ : Dyad T → ℝ) (J : Dyad T) :
    vv ell u j tau n (merge xi0 ρ) J = vv ell u j tau n xi0 J := by
  simp only [vv, adv_merge]

lemma rr_merge (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ) (xi0 : EpochSeed T)
    (ρ : Dyad T → ℝ) :
    rr ell u j tau n (merge xi0 ρ) = rr ell u j tau n xi0 := by
  simp only [rr, vv_merge]

lemma vv_measurable (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ) (J : Dyad T) :
    Measurable fun xi : EpochSeed T => vv ell u j tau n xi J := by
  have h := (cont_measurable ell u j tau).2.2.2.2.2.2.2.2.2.2.1 J n
  unfold vv
  exact (h.const_mul _).div_const _

lemma YY_measurable (m : ℝ) (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ) :
    Measurable fun xi : EpochSeed T => YY m ell u j tau n xi := by
  have hv := vv_measurable (T := T) ell u j tau n
  have hr : Measurable fun xi : EpochSeed T => rr ell u j tau n xi := by
    unfold rr; exact Finset.measurable_sum _ fun J _ => hv J
  have hl : Measurable fun xi : EpochSeed T => lam m (rr ell u j tau n xi) := by
    unfold lam
    exact measurable_const.min ((measurable_const.max hr).div_const _)
  unfold YY
  refine ((hl.mul hr).sub (Finset.measurable_sum _ fun J _ => ?_)).sub
    ((measurable_const.mul (hl.pow_const 2)).div_const _)
  refine Measurable.ite ?_ (hv J) measurable_const
  exact measurableSet_le (measurable_pi_apply _) (hv J)

lemma YY_merge (m : ℝ) (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ) (xi0 : EpochSeed T)
    (ρ : Dyad T → ℝ) :
    YY m ell u j tau n (merge xi0 ρ) =
      ∑ J ∈ cover T tau n u, (lam m (rr ell u j tau n xi0) * vv ell u j tau n xi0 J -
        (if ρ J ≤ vv ell u j tau n xi0 J then vv ell u j tau n xi0 J else 0)) -
      m * lam m (rr ell u j tau n xi0) ^ 2 / 2 := by
  unfold YY
  rw [rr_merge]
  simp only [vv_merge]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

lemma inner_bound (m : ℝ) (hm : 0 < m) (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ)
    (hcard : ((cover T tau n u).card : ℝ) ≤ m) (xi0 : EpochSeed T) :
    ∫⁻ ρ, ENNReal.ofReal (Real.exp (YY m ell u j tau n (merge xi0 ρ))) ∂rateLaw T ≤ 1 := by
  set lm := lam m (rr ell u j tau n xi0) with hlm
  set v := fun J => vv ell u j tau n xi0 J with hv
  have hl0 : 0 ≤ lm := lam_nonneg _ _ hm
  have hl1 : lm ≤ 1 := lam_le_one _ _
  let g : Dyad T → ℝ → ℝ := fun J x => if J ∈ cover T tau n u then
    Real.exp (lm * v J - if x ≤ v J then v J else 0) else 1
  have hF : ∀ ρ : Dyad T → ℝ, Real.exp (YY m ell u j tau n (merge xi0 ρ)) =
      Real.exp (-(m * lm ^ 2 / 2)) * ∏ J, g J (ρ J) := by
    intro ρ
    rw [YY_merge, sub_eq_add_neg, Real.exp_add, Real.exp_sum, mul_comm]
    congr 1
    simp only [g]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hgm : ∀ J, Measurable (g J) := by
    intro J
    simp only [g]
    split_ifs
    · exact Real.measurable_exp.comp (measurable_const.sub
        (Measurable.ite measurableSet_Iic measurable_const measurable_const))
    · exact measurable_const
  have hgnn : ∀ J x, 0 ≤ g J x := by
    intro J x; simp only [g]; split_ifs <;> positivity
  have hgb : ∀ J x, g J x ≤ Real.exp (|lm * v J| + |v J|) := by
    intro J x
    have h1 := le_abs_self (lm * v J)
    have h2 := neg_abs_le (v J)
    have h3 := abs_nonneg (v J)
    have h4 := abs_nonneg (lm * v J)
    simp only [g]
    by_cases hJ : J ∈ cover T tau n u
    · rw [if_pos hJ]
      apply Real.exp_le_exp.mpr
      by_cases hx : x ≤ v J
      · rw [if_pos hx]; linarith
      · rw [if_neg hx]; linarith
    · rw [if_neg hJ]; exact Real.one_le_exp (by positivity)
  have hmeasF : Measurable fun ρ : Dyad T → ℝ => Real.exp (-(m * lm ^ 2 / 2)) * ∏ J, g J (ρ J) :=
    measurable_const.mul (Finset.measurable_prod _ fun J _ => (hgm J).comp (measurable_pi_apply J))
  have hint : Integrable (fun ρ : Dyad T → ℝ => Real.exp (-(m * lm ^ 2 / 2)) * ∏ J, g J (ρ J))
      (rateLaw T) := by
    refine Integrable.of_bound hmeasF.aestronglyMeasurable
      (Real.exp (-(m * lm ^ 2 / 2)) * ∏ J, Real.exp (|lm * v J| + |v J|)) (ae_of_all _ fun ρ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun J _ => hgnn J _))]
    gcongr with J
    exact hgb J _
  simp_rw [hF]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ρ =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun J _ => hgnn J _))]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_const_mul]
  unfold rateLaw
  rw [integral_fintype_prod_eq_prod (fun J x => g J x)]
  have hprod : ∏ J, ∫ x, g J x ∂uniform01 ≤
      ∏ J, (if J ∈ cover T tau n u then Real.exp (lm ^ 2 / 2) else 1) := by
    apply Finset.prod_le_prod
    · intro J _; exact integral_nonneg fun x => hgnn J x
    · intro J _
      simp only [g]
      split_ifs
      · exact factor_bound lm (v J) hl0 hl1
      · simp
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at hprod
  calc Real.exp (-(m * lm ^ 2 / 2)) * ∏ J, ∫ x, g J x ∂uniform01
      ≤ Real.exp (-(m * lm ^ 2 / 2)) * Real.exp (lm ^ 2 / 2) ^ (cover T tau n u).card := by
        gcongr
    _ = Real.exp (-(m * lm ^ 2 / 2) + (cover T tau n u).card * (lm ^ 2 / 2)) := by
        rw [Real.exp_add, ← Real.exp_nat_mul]
    _ ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        nlinarith [sq_nonneg lm]

lemma outer_bound (m : ℝ) (hm : 0 < m) (ell : LossTable K) (u : ℕ → Fin K) (j tau n : ℕ)
    (hcard : ((cover T tau n u).card : ℝ) ≤ m) :
    ∫⁻ xi, ENNReal.ofReal (Real.exp (YY m ell u j tau n xi)) ∂epochLaw T ≤ 1 := by
  have hmeas : Measurable fun xi : EpochSeed T => ENNReal.ofReal (Real.exp (YY m ell u j tau n xi)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (YY_measurable m ell u j tau n))
  rw [← (merge_preserving T).lintegral_comp hmeas]
  rw [lintegral_prod (fun p : EpochSeed T × (Dyad T → ℝ) =>
      ENNReal.ofReal (Real.exp (YY m ell u j tau n (merge p.1 p.2))))
    (hmeas.comp (merge_measurable (T := T))).aemeasurable]
  calc ∫⁻ xi0, ∫⁻ ρ, ENNReal.ofReal (Real.exp (YY m ell u j tau n (merge xi0 ρ)))
        ∂rateLaw T ∂epochLaw T ≤ ∫⁻ _xi0, 1 ∂epochLaw T :=
        lintegral_mono fun xi0 => inner_bound m hm ell u j tau n hcard xi0
    _ = 1 := by simp

end main

/-- The algebra of (36): the choice λ⋆ = min{1, r/m} inverts the exponential tail bound. -/
lemma key_alg (m r w c : ℝ) (hm : 0 < m) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hY : lam m r * r - w - m * lam m r ^ 2 / 2 < c) :
    r ≤ (w + c) + Real.sqrt (2 * m * (w + c)) := by
  have hs := Real.sqrt_nonneg (2 * m * (w + c))
  rcases le_or_gt r 0 with hr | hr
  · linarith
  have hmax : max 0 r = r := max_eq_right hr.le
  rcases le_or_gt r m with hrm | hrm
  · have hl : lam m r = r / m := by
      unfold lam; rw [hmax]; exact min_eq_right ((div_le_one hm).mpr hrm)
    rw [hl] at hY
    have e : r / m * r - w - m * (r / m) ^ 2 / 2 = r ^ 2 / (2 * m) - w := by
      field_simp; ring
    rw [e] at hY
    have h2 : r ^ 2 < 2 * m * (w + c) := by
      have : r ^ 2 / (2 * m) < w + c := by linarith
      rwa [div_lt_iff₀ (by positivity), mul_comm] at this
    have : r < Real.sqrt (2 * m * (w + c)) := Real.lt_sqrt hr.le |>.mpr h2
    linarith
  · have hl : lam m r = 1 := by
      unfold lam; rw [hmax]; exact min_eq_left ((one_le_div hm).mpr hrm.le)
    rw [hl] at hY
    have hwc : m / 2 < w + c := by linarith
    have : m / 2 ≤ Real.sqrt (2 * m * (w + c)) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith

end SwitchingRegret.Dyadic.L44

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.L44

theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    (epochLaw T) {xi | (W ell u j tau xi n + d K T j * L T / 2) / alpha T +
      Real.sqrt (2 * (S + 1 : ℕ) * L T * d K T j *
        (W ell u j tau xi n + d K T j * L T / 2)) / alpha T < advantageSum ell u j tau xi n}
      ≤ ENNReal.ofReal (delta0 T) := by
  obtain ⟨hlog1, hL8, -, hL9, -, heta, -⟩ := constants_facts hK hT
  have hLpos : (0 : ℝ) < L T := by exact_mod_cast (by omega : 0 < L T)
  have hαpos : 0 < alpha T := by unfold alpha; positivity
  have hηpos := heta j
  have hdpos : 0 < d K T j := by unfold d; positivity
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  set m : ℝ := ((S + 1 : ℕ) : ℝ) * (L T : ℝ) with hmdef
  have hm : 0 < m := by positivity
  have htau1 : 1 ≤ tau := (Finset.mem_Icc.mp htau).1
  have hn1 := Finset.mem_Icc.mp hn
  have hcard : ((cover T tau n u).card : ℝ) ≤ m := by
    have := (lemma_4_3 hK hT S hS u hu tau n htau1 hn1.1 hn1.2).2.2
    rw [hmdef]; exact_mod_cast this
  set c : ℝ := 3 * Real.log T with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hcL : c ≤ (L T : ℝ) / 2 := by linarith
  -- rates are a.s. positive
  have hae : ∀ᵐ xi ∂epochLaw T, ∀ J : Dyad T, 0 < rateSeed xi J := by
    rw [ae_all_iff]; intro J
    have h01 : ∀ᵐ x ∂uniform01, 0 < x :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => hx.1)
    unfold epochLaw
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : SeedKey T => uniform01)
      (i := .inr (.inr (.inr J)))).eventually h01
  have hsub : {xi | (W ell u j tau xi n + d K T j * L T / 2) / alpha T +
      Real.sqrt (2 * (S + 1 : ℕ) * L T * d K T j *
        (W ell u j tau xi n + d K T j * L T / 2)) / alpha T < advantageSum ell u j tau xi n}
      ≤ᵐ[epochLaw T] {xi | ENNReal.ofReal (Real.exp c) ≤
        ENNReal.ofReal (Real.exp (YY m ell u j tau n xi))} := by
    filter_upwards [hae] with xi hxi hB
    replace hB : (W ell u j tau xi n + d K T j * L T / 2) / alpha T +
      Real.sqrt (2 * (S + 1 : ℕ) * L T * d K T j *
        (W ell u j tau xi n + d K T j * L T / 2)) / alpha T < advantageSum ell u j tau xi n := hB
    show ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal (Real.exp (YY m ell u j tau n xi))
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    by_contra hlt
    push Not at hlt
    set v := fun J => vv ell u j tau n xi J with hv
    set w := ∑ J ∈ cover T tau n u, (if rateSeed xi J ≤ v J then v J else 0) with hw
    set r := rr ell u j tau n xi with hr
    have hw0 : 0 ≤ w := by
      apply Finset.sum_nonneg; intro J _
      split_ifs with h
      · linarith [hxi J]
      · exact le_refl _
    have hW : W ell u j tau xi n = d K T j * w := by
      unfold W
      rw [hw, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro J _
      have hU := hxi J
      have hcond : 4 * (L T : ℝ) ≤ intervalRate K T j xi J * advantage ell u j tau xi J n ↔
          rateSeed xi J ≤ v J := by
        simp only [hv, vv, intervalRate, d]
        rw [div_mul_eq_mul_div, le_div_iff₀ hU,
          show alpha T * advantage ell u j tau xi J n / (4 * (L T : ℝ) / eta K T j) =
            alpha T * eta K T j * advantage ell u j tau xi J n / (4 * L T) by
              field_simp,
          le_div_iff₀ (by positivity)]
        constructor <;> intro h <;> linarith
      by_cases h : rateSeed xi J ≤ v J
      · rw [if_pos (hcond.mpr h), if_pos h]
        simp only [hv, vv]; field_simp
      · rw [if_neg (fun h' => h (hcond.mp h')), if_neg h]; ring
    have hsum : advantageSum ell u j tau xi n = r * d K T j / alpha T := by
      simp only [hr, rr, vv, advantageSum]
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl; intro J _
      field_simp
    have hYdef : YY m ell u j tau n xi = lam m r * r - w - m * lam m r ^ 2 / 2 := rfl
    rw [hYdef] at hlt
    have hkey := key_alg m r w c hm hw0 hc0 hlt
    -- rewrite the event
    set h := w + (L T : ℝ) / 2 with hhdef
    have hWh : W ell u j tau xi n + d K T j * L T / 2 = d K T j * h := by rw [hW]; ring
    have hsq : Real.sqrt (2 * ((S + 1 : ℕ) : ℝ) * L T * d K T j * (d K T j * h)) =
        d K T j * Real.sqrt (2 * m * h) := by
      rw [show 2 * ((S + 1 : ℕ) : ℝ) * L T * d K T j * (d K T j * h) =
          d K T j ^ 2 * (2 * m * h) by rw [hmdef]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdpos.le]
    rw [hWh, hsq, hsum] at hB
    have hB' : h + Real.sqrt (2 * m * h) < r := by
      have e : d K T j * h / alpha T + d K T j * Real.sqrt (2 * m * h) / alpha T =
          (h + Real.sqrt (2 * m * h)) * (d K T j / alpha T) := by ring
      have e2 : r * d K T j / alpha T = r * (d K T j / alpha T) := by ring
      rw [e, e2] at hB
      exact lt_of_mul_lt_mul_right hB (by positivity)
    have hmono : (w + c) + Real.sqrt (2 * m * (w + c)) ≤ h + Real.sqrt (2 * m * h) := by
      have : w + c ≤ h := by rw [hhdef]; linarith
      have := Real.sqrt_le_sqrt (by nlinarith : 2 * m * (w + c) ≤ 2 * m * h)
      linarith
    linarith
  have hmeasY : Measurable fun xi : EpochSeed T =>
      ENNReal.ofReal (Real.exp (YY m ell u j tau n xi)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (YY_measurable m ell u j tau n))
  have hε0 : ENNReal.ofReal (Real.exp c) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos c)).ne'
  calc _ ≤ epochLaw T {xi | ENNReal.ofReal (Real.exp c) ≤
        ENNReal.ofReal (Real.exp (YY m ell u j tau n xi))} := measure_mono_ae hsub
    _ ≤ (∫⁻ xi, ENNReal.ofReal (Real.exp (YY m ell u j tau n xi)) ∂epochLaw T) /
          ENNReal.ofReal (Real.exp c) :=
        meas_ge_le_lintegral_div hmeasY.aemeasurable hε0 ENNReal.ofReal_ne_top
    _ ≤ 1 / ENNReal.ofReal (Real.exp c) :=
        ENNReal.div_le_div_right (outer_bound m hm ell u j tau n hcard) _
    _ = ENNReal.ofReal (delta0 T) := by
        have hexp : Real.exp c = (T : ℝ) ^ 3 := by
          rw [hcdef, show (3 : ℝ) * Real.log T = ((3 : ℕ) : ℝ) * Real.log T by norm_num,
            Real.exp_nat_mul, Real.exp_log hTpos]
        rw [hexp, one_div, ← ENNReal.ofReal_inv_of_pos (by positivity)]
        unfold delta0
        rw [zpow_neg, zpow_ofNat]
