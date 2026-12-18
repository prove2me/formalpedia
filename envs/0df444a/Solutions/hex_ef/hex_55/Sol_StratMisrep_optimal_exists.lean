-- Prove2me | solution 1 for StratMisrep.optimal_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:03:52.986078+00:00
-- url     : https://prove2.me/submissions/1fcd282a-04e5-48fa-b442-f8772d878412

import Mathlib
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
import Definitions.hex_7b.hex_ac.Def_StratMisrep_Valpha
import Theorems.hex_8a.hex_34.Thm_ScreeningFrontiers_helly_selection_on

open MeasureTheory Set

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable (D : ValueDist)

lemma integrableOn_f : IntegrableOn D.f (Icc D.lo D.hi) := by
  have := D.f_intervalIntegrable
  rwa [intervalIntegrable_iff_integrableOn_Icc_of_le D.lo_lt_hi.le] at this

lemma law_apply {s : Set ℝ} (hs : MeasurableSet s) :
    D.law s = ∫⁻ x in s ∩ Icc D.lo D.hi, ENNReal.ofReal (D.f x) := by
  rw [ValueDist.law, withDensity_apply _ hs, Measure.restrict_restrict hs]

lemma law_univ : D.law univ = 1 := by
  rw [law_apply D MeasurableSet.univ, univ_inter,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_f D)
      (ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (D.f_pos x hx).le))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le D.lo_lt_hi.le,
    D.f_integral]
  simp

instance isProb : IsProbabilityMeasure D.law := ⟨law_univ D⟩

lemma law_compl : D.law (Icc D.lo D.hi)ᶜ = 0 := by
  rw [law_apply D measurableSet_Icc.compl]
  simp

lemma ae_mem : ∀ᵐ x ∂D.law, x ∈ Icc D.lo D.hi := by
  exact mem_ae_iff.2 (law_compl D)

lemma integral_eq_Icc (g : ℝ → ℝ) : ∫ x, g x ∂D.law = ∫ x in Icc D.lo D.hi, g x ∂D.law := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem D)]

lemma cdf_mono : Monotone D.cdf := by
  intro x y hxy
  unfold ValueDist.cdf
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 hxy))

lemma cdf_nonneg (x : ℝ) : 0 ≤ D.cdf x := ENNReal.toReal_nonneg

lemma cdf_le_one (x : ℝ) : D.cdf x ≤ 1 := by
  unfold ValueDist.cdf
  have : D.law (Iic x) ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

lemma cdf_measurable : Measurable D.cdf := (cdf_mono D).measurable

lemma cdf_eq_integral {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    D.cdf θ = ∫ x in D.lo..θ, D.f x := by
  have hle : D.lo ≤ θ := hθ.1
  have hhi : θ ≤ D.hi := hθ.2
  have hlaw : D.law (Iic θ) = ∫⁻ x in Icc D.lo θ, ENNReal.ofReal (D.f x) := by
    rw [law_apply D measurableSet_Iic]
    have hinter : Iic θ ∩ Icc D.lo D.hi = Icc D.lo θ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨hx1, hx2, _⟩ => ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ => ⟨hx2, hx1, hx2.trans hhi⟩⟩
    rw [hinter]
  have hint_icc : IntegrableOn D.f (Icc D.lo θ) volume :=
    (integrableOn_f D).mono_set (Icc_subset_Icc le_rfl hhi)
  have hnn : ∀ᵐ x ∂(volume.restrict (Icc D.lo θ)), 0 ≤ D.f x :=
    ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (D.f_pos x ⟨hx.1, hx.2.trans hhi⟩).le)
  rw [ValueDist.cdf, hlaw, ← ofReal_integral_eq_lintegral_ofReal hint_icc hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), intervalIntegral.integral_of_le hle,
    integral_Icc_eq_integral_Ioc]

lemma cdf_lo : D.cdf D.lo = 0 := by
  rw [cdf_eq_integral D ⟨le_rfl, D.lo_lt_hi.le⟩]; simp

lemma cdf_hi : D.cdf D.hi = 1 := by
  rw [cdf_eq_integral D ⟨D.lo_lt_hi.le, le_rfl⟩, D.f_integral]

lemma cdf_sub {x y : ℝ} (hx : D.lo ≤ x) (hxy : x ≤ y) (hy : y ≤ D.hi) :
    D.cdf y - D.cdf x = ∫ t in x..y, D.f t := by
  have h1 : IntervalIntegrable D.f volume D.lo x :=
    D.f_intervalIntegrable.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc.mpr (Or.inl ⟨hx, hxy.trans hy⟩)))
  have h2 : IntervalIntegrable D.f volume x y :=
    D.f_intervalIntegrable.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hx, hxy.trans hy⟩))
      (mem_uIcc.mpr (Or.inl ⟨hx.trans hxy, hy⟩)))
  rw [cdf_eq_integral D ⟨hx, hxy.trans hy⟩, cdf_eq_integral D ⟨hx.trans hxy, hy⟩,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

lemma f_ii {x y : ℝ} (hx : D.lo ≤ x) (hxy : x ≤ y) (hy : y ≤ D.hi) :
    IntervalIntegrable D.f volume x y :=
  D.f_intervalIntegrable.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hx, hxy.trans hy⟩))
    (mem_uIcc.mpr (Or.inl ⟨hx.trans hxy, hy⟩)))

lemma f_continuousOn {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) :
    ContinuousOn D.f (Icc D.lo D.hi) := by
  intro x hx
  obtain ⟨d, hd, -⟩ := (hA.2.2.2 x hx).2.2
  exact hd.continuousWithinAt

lemma cdf_sub_ge {β : ℝ} (hβ : ∀ x ∈ Icc D.lo D.hi, β ≤ D.f x) {x y : ℝ} (hx : D.lo ≤ x)
    (hxy : x ≤ y) (hy : y ≤ D.hi) : β * (y - x) ≤ D.cdf y - D.cdf x := by
  rw [cdf_sub D hx hxy hy]
  have : ∫ _ in x..y, β = β * (y - x) := by simp; ring
  rw [← this]
  exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const (f_ii D hx hxy hy)
    (fun t ht => hβ t ⟨hx.trans ht.1, ht.2.trans hy⟩)

lemma cdf_sub_le {β : ℝ} (hβ : ∀ x ∈ Icc D.lo D.hi, D.f x ≤ β) {x y : ℝ} (hx : D.lo ≤ x)
    (hxy : x ≤ y) (hy : y ≤ D.hi) : D.cdf y - D.cdf x ≤ β * (y - x) := by
  rw [cdf_sub D hx hxy hy]
  have : ∫ _ in x..y, β = β * (y - x) := by simp; ring
  rw [← this]
  exact intervalIntegral.integral_mono_on hxy (f_ii D hx hxy hy) intervalIntegrable_const
    (fun t ht => hβ t ⟨hx.trans ht.1, ht.2.trans hy⟩)

lemma subst (hfc : ContinuousOn D.f (Icc D.lo D.hi)) (φ : ℝ → ℝ) (hφ : Continuous φ)
    {a b : ℝ} (ha : D.lo ≤ a) (hab : a ≤ b) (hb : b ≤ D.hi) :
    ∫ x in Icc a b, φ (D.cdf x) ∂D.law = ∫ u in D.cdf a..D.cdf b, φ u := by
  have hsub : Icc a b ⊆ Icc D.lo D.hi := Icc_subset_Icc ha hb
  have hmeasρ : Measurable (fun x => ENNReal.ofReal (D.f x)) :=
    ENNReal.measurable_ofReal.comp D.f_measurable
  have step1 : ∫ x in Icc a b, φ (D.cdf x) ∂D.law = ∫ x in Icc a b, D.f x * φ (D.cdf x) := by
    rw [ValueDist.law, restrict_withDensity measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hsub,
      integral_withDensity_eq_integral_toReal_smul hmeasρ
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (D.f_pos x (hsub hx)).le]
  rw [step1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  set G : ℝ → ℝ := fun x => ∫ t in D.lo..x, D.f t with hG
  set Φ : ℝ → ℝ := fun u => ∫ t in (0:ℝ)..u, φ t with hΦdef
  have hGeq : ∀ x ∈ Icc a b, D.cdf x = G x := fun x hx => cdf_eq_integral D (hsub hx)
  have hΦ : ∀ y, HasDerivAt Φ (φ y) y := fun y => (hφ.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun y => (hΦ y).continuousAt
  have hGd : ∀ x ∈ Ioo a b, HasDerivAt G (D.f x) x := by
    intro x hx
    have hxI : x ∈ Ioo D.lo D.hi := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    apply intervalIntegral.integral_hasDerivAt_right
    · exact f_ii D le_rfl hxI.1.le hxI.2.le
    · exact D.f_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    · exact hfc.continuousAt (Icc_mem_nhds hxI.1 hxI.2)
  have hGc : ContinuousOn G (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := D.f)
      (a := D.lo) (b := D.hi) (by rw [uIcc_of_le D.lo_lt_hi.le]; exact integrableOn_f D)
    rw [uIcc_of_le D.lo_lt_hi.le] at this
    exact this.mono hsub
  have key : ∫ x in a..b, φ (G x) * D.f x = Φ (G b) - Φ (G a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    · exact hΦc.comp_continuousOn hGc
    · intro x hx; exact (hΦ (G x)).comp x (hGd x hx)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact (hφ.comp_continuousOn hGc).mul (hfc.mono hsub)
  have h2 : ∫ x in a..b, D.f x * φ (D.cdf x) = ∫ x in a..b, φ (G x) * D.f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only
    rw [hGeq x hx, mul_comm]
  rw [h2, key, hGeq a ⟨le_rfl, hab⟩, hGeq b ⟨hab, le_rfl⟩]
  simp only [Φ]
  rw [intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
    (hφ.intervalIntegrable _ _)]

lemma subst_full (hfc : ContinuousOn D.f (Icc D.lo D.hi)) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ x, φ (D.cdf x) ∂D.law = ∫ u in (0:ℝ)..1, φ u := by
  rw [integral_eq_Icc, subst D hfc φ hφ le_rfl D.lo_lt_hi.le le_rfl, cdf_lo, cdf_hi]

lemma integrable_comp_cdf (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Integrable (fun x => φ (D.cdf x)) D.law := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine Integrable.of_bound (hφ.measurable.comp (cdf_measurable D)).aestronglyMeasurable C
    (ae_of_all _ (fun x => hC _ ⟨cdf_nonneg D x, cdf_le_one D x⟩))

lemma QE_one (n : ℕ) (θ : ℝ) : QE D n 1 θ = D.cdf θ ^ (n - 1) := by
  simp [QE]

/-- the quantile-space majorant of an implementable utility for the winner-take-all rule -/
noncomputable def hfun (n : ℕ) (K c u : ℝ) : ℝ := (min u c) ^ (n - 1) + K * max (u - c) 0

lemma hfun_cont (n : ℕ) (K c : ℝ) : Continuous (hfun n K c) := by
  unfold hfun; fun_prop

lemma U_le_hfun {b1lo b1hi b2 η : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η) {n : ℕ}
    (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (U : ℝ → ℝ)
    (hU : ∀ θ ∈ Icc D.lo D.hi, ∀ t ∈ Icc D.lo θ, U θ ≤ QE D n 1 t + η * (θ - t))
    {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) : U θ ≤ hfun n (η / b1lo) c (D.cdf θ) := by
  have hβ : 0 < b1lo := hA.1
  have hβf : ∀ x ∈ Icc D.lo D.hi, b1lo ≤ D.f x := fun x hx => (hA.2.2.2 x hx).1
  set u := D.cdf θ with hu
  have hK : 0 ≤ η / b1lo := (div_pos hη hβ).le
  unfold hfun
  by_cases huc : u ≤ c
  · have := hU θ hθ θ ⟨hθ.1, le_rfl⟩
    rw [QE_one, sub_self, mul_zero, add_zero] at this
    rw [min_eq_left huc]
    have : 0 ≤ η / b1lo * max (u - c) 0 := mul_nonneg hK (le_max_right _ _)
    linarith
  · push Not at huc
    rw [min_eq_right huc.le, max_eq_left (by linarith)]
    set s := (u - c) / b1lo with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hβ.le
    have hcn : 0 ≤ c ^ (n - 1) := pow_nonneg hc0 _
    have hηs : η * s = η / b1lo * (u - c) := by rw [hs]; ring
    by_cases hlo : D.lo ≤ θ - s
    · have h1 := hU θ hθ (θ - s) ⟨hlo, by linarith⟩
      have h2 := cdf_sub_ge D hβf hlo (by linarith : θ - s ≤ θ) hθ.2
      have h3 : D.cdf (θ - s) ≤ c := by
        have : b1lo * (θ - (θ - s)) = u - c := by rw [hs]; field_simp; ring
        linarith
      have h4 : D.cdf (θ - s) ^ (n - 1) ≤ c ^ (n - 1) :=
        pow_le_pow_left₀ (cdf_nonneg D _) h3 _
      rw [QE_one] at h1
      have : θ - (θ - s) = s := by ring
      rw [this, hηs] at h1
      linarith
    · push Not at hlo
      have h1 := hU θ hθ D.lo ⟨le_rfl, hθ.1⟩
      rw [QE_one, cdf_lo, zero_pow (by omega), zero_add] at h1
      have : η * (θ - D.lo) ≤ η * s := mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith

lemma integral_hfun {n : ℕ} (hn : 2 ≤ n) {K c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ u in (0:ℝ)..1, hfun n K c u = c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2 := by
  have hcont := hfun_cont n K c
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have e1 : ∫ u in (0:ℝ)..c, hfun n K c u = ∫ u in (0:ℝ)..c, u ^ (n - 1) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc0] at hu
    simp only [hfun]
    rw [min_eq_left hu.2, max_eq_right (by linarith [hu.2]), mul_zero, add_zero]
  have e2 : ∫ u in c..1, hfun n K c u = ∫ u in c..1, (c ^ (n - 1) + K * (u - c)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc1] at hu
    simp only [hfun]
    rw [min_eq_right hu.1, max_eq_left (by linarith [hu.1])]
  rw [e1, e2, integral_pow]
  have e3 : ∫ u in c..1, (c ^ (n - 1) + K * (u - c)) =
      (c ^ (n - 1) * 1 + K / 2 * (1 - c) ^ 2) - (c ^ (n - 1) * c + K / 2 * (c - c) ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => c ^ (n - 1) * u + K / 2 * (u - c) ^ 2)
    · intro x _
      have := ((hasDerivAt_id x).const_mul (c ^ (n - 1))).add
        ((((hasDerivAt_id x).sub_const c).pow 2).const_mul (K / 2))
      convert this using 1
      · funext y; simp only [Pi.add_apply, Pi.pow_apply, id]
      · simp; ring
    · exact (by fun_prop : Continuous fun u => c ^ (n - 1) + K * (u - c)).intervalIntegrable _ _
  rw [e3]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have : (((n - 1 : ℕ) : ℝ) + 1) = n := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this, zero_pow (by omega)]
  ring

lemma exp_tail_bound {m : ℝ} (hm : 1 ≤ m) : (1 + m) * Real.exp (-(m / 2)) ≤ 16 / m := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0:ℝ) ≤ m / 2)
  have hpos : 0 < Real.exp (m / 2) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by linarith)]
  nlinarith

lemma pow_le_exp {m : ℝ} {n : ℕ} (hn : 2 ≤ n) (hm0 : 0 ≤ m) (hmn : m ≤ n) :
    (1 - m / n) ^ (n - 1) ≤ Real.exp (-(m / 2)) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h0 : 0 ≤ 1 - m / n := by rw [sub_nonneg, div_le_one hnpos]; exact hmn
  have h1 : 1 - m / n ≤ Real.exp (-(m / n)) := by linarith [Real.add_one_le_exp (-(m / n))]
  calc (1 - m / n) ^ (n - 1) ≤ Real.exp (-(m / n)) ^ (n - 1) := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-(m / n) * ((n - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(m / 2)) := by
        apply Real.exp_le_exp.2
        rw [Nat.cast_sub (by omega)]
        push_cast
        have : (2:ℝ) ≤ n := by exact_mod_cast hn
        rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hnpos]
        nlinarith

/-- The total utility in any incentive-compatible implementation of the winner-take-all rule
vanishes as `n → ∞`. -/
lemma wta_vanish {b1lo b1hi b2 η : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η) :
    ∀ ε > 0, ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ U : ℝ → ℝ,
      (∀ θ ∈ Icc D.lo D.hi, ∀ t ∈ Icc D.lo θ, U θ ≤ QE D n 1 t + η * (θ - t)) →
      (n : ℝ) * ∫ θ, U θ ∂D.law ≤ ε := by
  intro ε hε
  have hβ : 0 < b1lo := hA.1
  set K := η / b1lo with hKdef
  have hK : 0 < K := div_pos hη hβ
  set m : ℝ := 32 / ε + 1 with hmdef
  have hm1 : 1 ≤ m := by have : 0 < 32 / ε := by positivity
                         linarith
  refine ⟨⌈max m (K * m ^ 2 / ε)⌉₊ + 2, by omega, fun n hn U hU => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnR : (⌈max m (K * m ^ 2 / ε)⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hceil := Nat.le_ceil (max m (K * m ^ 2 / ε))
  have hmn : m ≤ n := by linarith [le_max_left m (K * m ^ 2 / ε)]
  have hKn : K * m ^ 2 / ε ≤ n := by linarith [le_max_right m (K * m ^ 2 / ε)]
  have hnpos : (0:ℝ) < n := by linarith
  set c := 1 - m / n with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef, sub_nonneg, div_le_one hnpos]; exact hmn
  have hc1 : c ≤ 1 := by rw [hcdef]; have : 0 ≤ m / n := by positivity
                         linarith
  have hfc := f_continuousOn D hA
  have hpt : ∀ᵐ θ ∂D.law, U θ ≤ hfun n K c (D.cdf θ) :=
    (ae_mem D).mono (fun θ hθ => U_le_hfun D hA hη hn2 hc0 U hU hθ)
  have hI : ∫ θ, hfun n K c (D.cdf θ) ∂D.law =
      c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2 := by
    rw [subst_full D hfc _ (hfun_cont n K c), integral_hfun hn2 hc0 hc1]
  have hform0 : 0 ≤ c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2 := by
    have : 0 ≤ 1 - c := by linarith
    positivity
  have hle : ∫ θ, U θ ∂D.law ≤ c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2 := by
    by_cases hint : Integrable U D.law
    · rw [← hI]
      exact integral_mono_ae hint (integrable_comp_cdf D _ (hfun_cont n K c)) hpt
    · rw [integral_undef hint]; exact hform0
  have h1c : 1 - c = m / n := by rw [hcdef]; ring
  have hcn : c ^ n ≤ c ^ (n - 1) := by
    calc c ^ n = c ^ (n - 1) * c := by rw [← pow_succ]; congr 1; omega
      _ ≤ c ^ (n - 1) * 1 := mul_le_mul_of_nonneg_left hc1 (pow_nonneg hc0 _)
      _ = c ^ (n - 1) := mul_one _
  have hexp := pow_le_exp hn2 (by linarith) hmn
  have htail := exp_tail_bound hm1
  have h16 : 16 / m ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    rw [hmdef]; field_simp; nlinarith
  have hK2 : K * m ^ 2 / (2 * n) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).1 hKn
    nlinarith
  calc (n : ℝ) * ∫ θ, U θ ∂D.law
      ≤ n * (c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hle hnpos.le
    _ = c ^ n + m * c ^ (n - 1) + K * m ^ 2 / (2 * n) := by
        rw [h1c]; field_simp
    _ ≤ (1 + m) * Real.exp (-(m / 2)) + K * m ^ 2 / (2 * n) := by
        have : c ^ n + m * c ^ (n - 1) ≤ (1 + m) * c ^ (n - 1) := by nlinarith
        have h2 : (1 + m) * c ^ (n - 1) ≤ (1 + m) * Real.exp (-(m / 2)) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
        linarith
    _ ≤ ε := by linarith

end SMInfra


open MeasureTheory Set

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable (D : ValueDist)

lemma pow_le_inv {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (n : ℕ) :
    v ^ n ≤ 1 / (1 + n * (1 - v)) := by
  set s := 1 - v
  have hs0 : 0 ≤ s := by simp [s]; linarith
  have h1 : 1 + n * s ≤ (1 + s) ^ n := one_add_mul_le_pow (by linarith) n
  have hpos : 0 < 1 + n * s := by positivity
  have h2 : v ^ n * (1 + s) ^ n ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    have : v * (1 + s) = 1 - s ^ 2 := by simp [s]; ring
    rw [this]; nlinarith
  rw [le_div_iff₀ hpos]
  calc v ^ n * (1 + n * s) ≤ v ^ n * (1 + s) ^ n :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hv0 _)
    _ ≤ 1 := h2

/-- the no-effort ramp in quantile space -/
noncomputable def gfun (L c u : ℝ) : ℝ := L * max (u - c) 0

lemma gfun_cont (L c : ℝ) : Continuous (gfun L c) := by unfold gfun; fun_prop

lemma integral_gfun {L c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ u in (0:ℝ)..1, gfun L c u = L * (1 - c) ^ 2 / 2 := by
  have hcont := gfun_cont L c
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have e1 : ∫ u in (0:ℝ)..c, gfun L c u = ∫ u in (0:ℝ)..c, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc0] at hu
    simp only [gfun]
    rw [max_eq_right (by linarith [hu.2]), mul_zero]
  have e2 : ∫ u in c..1, gfun L c u = ∫ u in c..1, L * (u - c) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc1] at hu
    simp only [gfun]
    rw [max_eq_left (by linarith [hu.1])]
  rw [e1, e2]
  have e3 : ∫ u in c..1, L * (u - c) = (L / 2 * (1 - c) ^ 2) - (L / 2 * (c - c) ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => L / 2 * (u - c) ^ 2)
    · intro x _
      have h1 : HasDerivAt (fun u : ℝ => u - c) 1 x := (hasDerivAt_id' x).sub_const c
      exact ((h1.fun_pow 2).const_mul (L / 2)).congr_deriv (by norm_num; ring)
    · exact (by fun_prop : Continuous fun u => L * (u - c)).intervalIntegrable _ _
  rw [e3]
  simp; ring

/-- (ĉIF) for the ramp, in quantile space. -/
lemma cif_num {n : ℕ} (hn : 1 ≤ n) {L a ε0 : ℝ} (hL : 0 < L) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hε0 : 0 < ε0) (hmass : L * a ^ 2 / 2 ≤ (1 - ε0) / n) (hLa : L * a * (1 + 1 / ε0) ≤ 1)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ u in v..1, gfun L (1 - a) u ≤ (1 - v ^ n) / n := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hcont := gfun_cont L (1 - a)
  have hgnn : ∀ u, 0 ≤ gfun L (1 - a) u := fun u => mul_nonneg hL.le (le_max_right _ _)
  -- bound A
  have hA : ∫ u in v..1, gfun L (1 - a) u ≤ L * a * (1 - v) := by
    have : ∫ _ in v..1, L * a = L * a * (1 - v) := by simp; ring
    rw [← this]
    apply intervalIntegral.integral_mono_on hv1 (hcont.intervalIntegrable _ _)
      intervalIntegrable_const
    intro u hu
    simp only [gfun]
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply max_le (by linarith [hu.2]) ha0
  -- bound B
  have hB : ∫ u in v..1, gfun L (1 - a) u ≤ (1 - ε0) / n := by
    have h := intervalIntegral.integral_mono_interval (μ := volume) (c := 0) (d := 1) hv0 hv1 le_rfl
      (ae_of_all _ (fun u => hgnn u)) (hcont.intervalIntegrable _ _)
    rw [integral_gfun (by linarith) (by linarith)] at h
    have : (1 - (1 - a)) = a := by ring
    rw [this] at h
    linarith
  have hpow := pow_le_inv hv0 hv1 n
  have hT : 0 < 1 + 1 / ε0 := by positivity
  by_cases hs : (1 / ε0) ≤ n * (1 - v)
  · -- v^n ≤ ε0
    have h1 : v ^ n ≤ ε0 := by
      calc v ^ n ≤ 1 / (1 + n * (1 - v)) := hpow
        _ ≤ 1 / (1 + 1 / ε0) := by
          apply one_div_le_one_div_of_le hT; linarith
        _ ≤ ε0 := by
          rw [div_le_iff₀ hT]; field_simp; linarith
    calc ∫ u in v..1, gfun L (1 - a) u ≤ (1 - ε0) / n := hB
      _ ≤ (1 - v ^ n) / n := by
        apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  · push Not at hs
    have hs0 : 0 ≤ 1 - v := by linarith
    have hden : 0 < 1 + n * (1 - v) := by positivity
    have h1 : (1 - v) / (1 + 1 / ε0) ≤ (1 - v ^ n) / n := by
      have h2 : (1 - v) / (1 + 1 / ε0) ≤ (1 - v) / (1 + n * (1 - v)) := by
        apply div_le_div_of_nonneg_left hs0 hden; linarith
      have h3 : (1 - v) / (1 + n * (1 - v)) ≤ (1 - v ^ n) / n := by
        rw [div_le_div_iff₀ hden hnpos]
        have := (le_div_iff₀ hden).1 hpow
        nlinarith
      linarith
    have h4 : L * a * (1 - v) ≤ (1 - v) / (1 + 1 / ε0) := by
      rw [le_div_iff₀ hT]
      nlinarith
    linarith

variable {D}

lemma U_integrable {η : ℝ} {Q U : ℝ → ℝ} (hIC : ICcond D η Q U) : Integrable U D.law := by
  have hlip : LipschitzOnWith (Real.toNNReal η) U (Icc D.lo D.hi) := by
    apply LipschitzOnWith.of_le_add_mul'
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · have h1 := (hIC.1 x hx y hy hxy).1
      have : 0 ≤ η * dist x y := by
        have h2 := (hIC.1 x hx y hy hxy).2
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        nlinarith
      linarith
    · have h2 := (hIC.1 y hy x hx hxy).2
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  have hcont : ContinuousOn U (Icc D.lo D.hi) := hlip.continuousOn
  have hmeas : AEStronglyMeasurable U D.law :=
    (hcont.aestronglyMeasurable measurableSet_Icc).mono_ac
      (withDensity_absolutelyContinuous _ _)
  refine Integrable.of_bound hmeas (|U D.lo| + |η| * (D.hi - D.lo)) ((ae_mem D).mono ?_)
  intro θ hθ
  have h := hIC.1 D.lo ⟨le_rfl, D.lo_lt_hi.le⟩ θ hθ hθ.1
  rw [Real.norm_eq_abs, abs_le]
  have hη' : η * (θ - D.lo) ≤ |η| * (D.hi - D.lo) := by
    calc η * (θ - D.lo) ≤ |η| * (θ - D.lo) :=
          mul_le_mul_of_nonneg_right (le_abs_self η) (by linarith [hθ.1])
      _ ≤ |η| * (D.hi - D.lo) := mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (abs_nonneg _)
  have := abs_nonneg (U D.lo)
  have := neg_abs_le (U D.lo)
  have := le_abs_self (U D.lo)
  have := abs_nonneg η
  have hhl : (0:ℝ) ≤ D.hi - D.lo := by linarith [D.lo_lt_hi]
  constructor <;> nlinarith [mul_nonneg (abs_nonneg η) hhl]

lemma obj_le {η α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n k : ℕ} {Q U : ℝ → ℝ}
    (hadm : Admissible D η n k Q U) : obj D α Q U ≤ α * D.hi + (1 - α) := by
  unfold obj
  have hpt : ∀ᵐ θ ∂D.law, α * θ * Q θ + (1 - α) * U θ ≤ α * D.hi + (1 - α) := by
    refine (ae_mem D).mono (fun θ hθ => ?_)
    have hQ := hadm.1 θ hθ
    have hUQ := hadm.2.2.2.2.1 θ hθ
    have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
    have h1 : θ * Q θ ≤ D.hi := by nlinarith [hθ.2]
    have h2 : α * θ * Q θ ≤ α * D.hi := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hα0
    have h3 : (1 - α) * U θ ≤ (1 - α) * 1 :=
      mul_le_mul_of_nonneg_left (hUQ.trans hQ.2) (by linarith)
    linarith
  by_cases hint : Integrable (fun θ => α * θ * Q θ + (1 - α) * U θ) D.law
  · calc ∫ θ, (α * θ * Q θ + (1 - α) * U θ) ∂D.law ≤ ∫ _, (α * D.hi + (1 - α)) ∂D.law :=
          integral_mono_ae hint (integrable_const _) hpt
      _ = α * D.hi + (1 - α) := by simp
  · rw [integral_undef hint]
    have : 0 ≤ α * D.hi := mul_nonneg hα0 (D.lo_nonneg.trans D.lo_lt_hi.le)
    linarith

lemma bdd_Vhat {η α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n k : ℕ) :
    BddAbove {v | ∃ Q U, Admissible D η n k Q U ∧ obj D α Q U = v} :=
  ⟨α * D.hi + (1 - α), by rintro _ ⟨Q, U, h, rfl⟩; exact obj_le hα0 hα1 h⟩

lemma integral_QE {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ, D.hi * QE D n 1 θ ∂D.law = D.hi / n := by
  simp_rw [QE_one]
  rw [subst_full D (f_continuousOn D hA) (fun u => D.hi * u ^ (n - 1)) (by fun_prop)]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have : (((n - 1 : ℕ) : ℝ) + 1) = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [this, zero_pow (by omega)]
  ring

lemma Valpha_le {b1lo b1hi b2 η α : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hsmall : ∀ U : ℝ → ℝ,
      (∀ θ ∈ Icc D.lo D.hi, ∀ t ∈ Icc D.lo θ, U θ ≤ QE D n 1 t + η * (θ - t)) →
      (n : ℝ) * ∫ θ, U θ ∂D.law ≤ B) :
    Valpha D η α n 1 (QE D n 1) ≤ (α * D.hi + (1 - α) * B) / n := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hhi : 0 ≤ D.hi := D.lo_nonneg.trans D.lo_lt_hi.le
  apply Real.sSup_le _ (by have : 0 ≤ 1 - α := by linarith
                           positivity)
  rintro v ⟨U, -, hadm, rfl⟩
  have hIC := hadm.2.2.2
  have hUint := U_integrable hIC
  have hQEm : Measurable (fun θ => θ * QE D n 1 θ) := by
    simp_rw [QE_one]
    exact measurable_id.mul ((cdf_measurable D).pow_const _)
  have hint1 : Integrable (fun θ => θ * QE D n 1 θ) D.law := by
    refine Integrable.of_bound hQEm.aestronglyMeasurable D.hi ((ae_mem D).mono ?_)
    intro θ hθ
    rw [QE_one, Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ D.cdf θ ^ (n - 1) := pow_nonneg (cdf_nonneg D _) _
    have h1 : D.cdf θ ^ (n - 1) ≤ 1 := pow_le_one₀ (cdf_nonneg D _) (cdf_le_one D _)
    have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
    constructor <;> nlinarith [hθ.2]
  have hsplit : obj D α (QE D n 1) U =
      α * ∫ θ, θ * QE D n 1 θ ∂D.law + (1 - α) * ∫ θ, U θ ∂D.law := by
    unfold obj
    have : (fun θ => α * θ * QE D n 1 θ + (1 - α) * U θ) =
        fun θ => α * (θ * QE D n 1 θ) + (1 - α) * U θ := by funext θ; ring
    rw [this, integral_add (hint1.const_mul _) (hUint.const_mul _), integral_const_mul,
      integral_const_mul]
  have hθQE : ∫ θ, θ * QE D n 1 θ ∂D.law ≤ D.hi / n := by
    rw [← integral_QE hA hn]
    apply integral_mono_ae hint1
    · simp_rw [QE_one]
      exact integrable_comp_cdf D (fun u => D.hi * u ^ (n - 1)) (by fun_prop)
    · refine (ae_mem D).mono (fun θ hθ => ?_)
      have h0 : 0 ≤ QE D n 1 θ := by rw [QE_one]; exact pow_nonneg (cdf_nonneg D _) _
      exact mul_le_mul_of_nonneg_right hθ.2 h0
  have hU := hsmall U (by
    intro θ hθ t ht
    have htI : t ∈ Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ.2⟩
    have h1 := (hIC.1 t htI θ hθ ht.2).2
    have h2 := hIC.2.1 t htI
    linarith)
  rw [hsplit]
  have hU' : ∫ θ, U θ ∂D.law ≤ B / n := by
    rw [le_div_iff₀ hnpos]; linarith
  calc α * ∫ θ, θ * QE D n 1 θ ∂D.law + (1 - α) * ∫ θ, U θ ∂D.law
      ≤ α * (D.hi / n) + (1 - α) * (B / n) := by
        gcongr
    _ = (α * D.hi + (1 - α) * B) / n := by ring

lemma max_sub_bounds {x y c : ℝ} (hxy : x ≤ y) :
    0 ≤ max (y - c) 0 - max (x - c) 0 ∧ max (y - c) 0 - max (x - c) 0 ≤ y - x := by
  constructor
  · have : max (x - c) 0 ≤ max (y - c) 0 := max_le_max (by linarith) le_rfl
    linarith
  · rcases le_total (x - c) 0 with h1 | h1 <;> rcases le_total (y - c) 0 with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]; linarith

lemma cum_QE {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    cumAlloc D (QE D n 1) θ = (1 - D.cdf θ ^ n) / n := by
  unfold cumAlloc
  simp_rw [QE_one]
  rw [subst D (f_continuousOn D hA) (fun u => u ^ (n - 1)) (by fun_prop) hθ.1 hθ.2 le_rfl,
    cdf_hi, integral_pow]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have : (((n - 1 : ℕ) : ℝ) + 1) = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [this, one_pow]

lemma ramp_admissible {b1lo b1hi b2 η : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    {n : ℕ} (hn : 1 ≤ n) {a ε0 : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hε0 : 0 < ε0)
    (hmass : (η / b1hi) * a ^ 2 / 2 ≤ (1 - ε0) / n)
    (hLa : (η / b1hi) * a * (1 + 1 / ε0) ≤ 1) :
    Admissible D η n 1 (fun θ => gfun (η / b1hi) (1 - a) (D.cdf θ))
      (fun θ => gfun (η / b1hi) (1 - a) (D.cdf θ)) := by
  have hB : 0 < b1hi := hA.2.1
  set L := η / b1hi with hLdef
  have hL : 0 < L := div_pos hη hB
  have hLa1 : L * a ≤ 1 := by
    have : L * a ≤ L * a * (1 + 1 / ε0) := by
      have : 0 ≤ L * a := by positivity
      have : 0 ≤ 1 / ε0 := by positivity
      nlinarith
    linarith
  have hBf : ∀ x ∈ Icc D.lo D.hi, D.f x ≤ b1hi := fun x hx => (hA.2.2.2 x hx).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ _
    simp only [gfun]
    refine ⟨mul_nonneg hL.le (le_max_right _ _), ?_⟩
    have : max (D.cdf θ - (1 - a)) 0 ≤ a := max_le (by linarith [cdf_le_one D θ]) ha0
    calc L * max (D.cdf θ - (1 - a)) 0 ≤ L * a := mul_le_mul_of_nonneg_left this hL.le
      _ ≤ 1 := hLa1
  · intro x _ y _ hxy
    simp only [gfun]
    exact mul_le_mul_of_nonneg_left (max_le_max (by linarith [cdf_mono D hxy]) le_rfl) hL.le
  · intro θ hθ
    rw [cum_QE hA hn hθ]
    unfold cumAlloc
    rw [subst D (f_continuousOn D hA) _ (gfun_cont _ _) hθ.1 hθ.2 le_rfl, cdf_hi]
    exact cif_num hn hL ha0 ha1 hε0 hmass hLa (cdf_nonneg D θ) (cdf_le_one D θ)
  · refine ⟨?_, fun θ _ => le_rfl, fun θ _ h => absurd h (lt_irrefl _)⟩
    intro x hx y hy hxy
    simp only [gfun]
    have hF := cdf_mono D hxy
    have hFd := cdf_sub_le D hBf hx.1 hxy hy.2
    obtain ⟨h1, h2⟩ := max_sub_bounds (c := 1 - a) hF
    constructor
    · rw [← mul_sub]; exact mul_nonneg hL.le h1
    · rw [← mul_sub]
      calc L * (max (D.cdf y - (1 - a)) 0 - max (D.cdf x - (1 - a)) 0)
          ≤ L * (D.cdf y - D.cdf x) := mul_le_mul_of_nonneg_left h2 hL.le
        _ ≤ L * (b1hi * (y - x)) := mul_le_mul_of_nonneg_left hFd hL.le
        _ = η * (y - x) := by rw [hLdef]; field_simp

lemma ramp_obj {b1lo b1hi b2 η α : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {a : ℝ} (ha0 : 0 ≤ a) (hLa1 : (η / b1hi) * a ≤ 1) (ha1 : a ≤ 1) :
    (α * (D.hi - a / b1lo) + (1 - α)) * ((η / b1hi) * a ^ 2 / 2) ≤
      obj D α (fun θ => gfun (η / b1hi) (1 - a) (D.cdf θ))
        (fun θ => gfun (η / b1hi) (1 - a) (D.cdf θ)) := by
  have hB : 0 < b1hi := hA.2.1
  have hβ : 0 < b1lo := hA.1
  set L := η / b1hi with hLdef
  have hL : 0 < L := div_pos hη hB
  have hβf : ∀ x ∈ Icc D.lo D.hi, b1lo ≤ D.f x := fun x hx => (hA.2.2.2 x hx).1
  set Q : ℝ → ℝ := fun θ => gfun L (1 - a) (D.cdf θ) with hQ
  set coef := α * (D.hi - a / b1lo) + (1 - α)
  have hQnn : ∀ θ, 0 ≤ Q θ := fun θ => mul_nonneg hL.le (le_max_right _ _)
  have hQ1 : ∀ θ, Q θ ≤ 1 := by
    intro θ
    have : max (D.cdf θ - (1 - a)) 0 ≤ a := max_le (by linarith [cdf_le_one D θ]) ha0
    calc L * max (D.cdf θ - (1 - a)) 0 ≤ L * a := mul_le_mul_of_nonneg_left this hL.le
      _ ≤ 1 := hLa1
  have hlow : ∫ θ, coef * Q θ ∂D.law = coef * (L * a ^ 2 / 2) := by
    rw [subst_full D (f_continuousOn D hA) (fun u => coef * gfun L (1 - a) u)
      (by have := gfun_cont L (1 - a); fun_prop)]
    rw [intervalIntegral.integral_const_mul, integral_gfun (by linarith) (by linarith)]
    ring_nf
  rw [← hlow]
  unfold obj
  have hQm : Measurable Q := (gfun_cont L (1 - a)).measurable.comp (cdf_measurable D)
  apply integral_mono_ae
  · exact integrable_comp_cdf D (fun u => coef * gfun L (1 - a) u)
      (by have := gfun_cont L (1 - a); fun_prop)
  · refine Integrable.of_bound (((measurable_id.const_mul α).mul hQm).add
      (hQm.const_mul _)).aestronglyMeasurable (α * D.hi + 1) ((ae_mem D).mono ?_)
    intro θ hθ
    have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
    have h0 := hQnn θ
    have h1 := hQ1 θ
    have e1 : 0 ≤ α * θ * Q θ := by positivity
    have e2 : α * θ * Q θ ≤ α * D.hi := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hα0; nlinarith [hθ.2]
    have e3 : 0 ≤ (1 - α) * Q θ := mul_nonneg (by linarith) h0
    have e4 : (1 - α) * Q θ ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  · refine (ae_mem D).mono (fun θ hθ => ?_)
    show coef * Q θ ≤ α * θ * Q θ + (1 - α) * Q θ
    have key : (D.hi - a / b1lo) * Q θ ≤ θ * Q θ := by
      by_cases hc : D.cdf θ ≤ 1 - a
      · have : Q θ = 0 := by
          simp only [hQ, gfun]; rw [max_eq_right (by linarith), mul_zero]
        rw [this]; simp
      · push Not at hc
        have h1 := cdf_sub_ge D hβf hθ.1 hθ.2 le_rfl
        rw [cdf_hi] at h1
        have h2 : D.hi - θ < a / b1lo := by
          rw [lt_div_iff₀ hβ]; nlinarith
        exact mul_le_mul_of_nonneg_right (by linarith) (hQnn θ)
    have : coef * Q θ = α * ((D.hi - a / b1lo) * Q θ) + (1 - α) * Q θ := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left key hα0
    nlinarith

theorem thm3_core {b1lo b1hi b2 η α : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ N : ℕ, ∃ δ : ℝ, 1 < δ ∧ ∀ n ≥ N, δ * Valpha D η α n 1 (QE D n 1) ≤ Vhat D η α n 1 := by
  obtain ⟨hα0, hα1⟩ := hα
  have hβ : 0 < b1lo := hA.1
  have hB : 0 < b1hi := hA.2.1
  have hhi : 0 < D.hi := lt_of_le_of_lt D.lo_nonneg D.lo_lt_hi
  set A := α * D.hi with hAdef
  set Bc := 1 - α with hBcdef
  have hA0 : 0 < A := mul_pos hα0 hhi
  have hBc0 : 0 < Bc := by rw [hBcdef]; linarith
  set ε0 := Bc / (8 * (A + Bc)) with hε0def
  have hε0 : 0 < ε0 := by positivity
  have hε0' : ε0 * (A + Bc) = Bc / 8 := by rw [hε0def]; field_simp
  set M := 1 - ε0 with hMdef
  have hε0lt : ε0 < 1 := by
    rw [hε0def, div_lt_one (by positivity)]; nlinarith
  have hM0 : 0 < M := by rw [hMdef]; linarith
  set L := η / b1hi with hLdef
  have hL : 0 < L := div_pos hη hB
  set γ := min (min (1 / (L * (1 + 1 / ε0))) (b1lo * Bc / (8 * α))) 1 with hγdef
  have hγ : 0 < γ := by
    rw [hγdef]; apply lt_min (lt_min (by positivity) (by positivity)) one_pos
  obtain ⟨N1, hN1, hwta⟩ := wta_vanish D hA hη (1 / 4) (by norm_num)
  refine ⟨max N1 (⌈2 * M / (L * γ ^ 2)⌉₊ + 1), (A + 3 * Bc / 4) / (A + Bc / 4), ?_, ?_⟩
  · rw [one_lt_div (by positivity)]; linarith
  intro n hn
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN2 : ⌈2 * M / (L * γ ^ 2)⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hnR : 2 * M / (L * γ ^ 2) ≤ n := by
    have h1 := Nat.le_ceil (2 * M / (L * γ ^ 2))
    have h2 : ((⌈2 * M / (L * γ ^ 2)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnN2
    push_cast at h2
    linarith
  set a := Real.sqrt (2 * M / (L * n)) with hadef
  have hx0 : 0 ≤ 2 * M / (L * n) := by positivity
  have ha2 : a ^ 2 = 2 * M / (L * n) := Real.sq_sqrt hx0
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have haγ : a ≤ γ := by
    rw [hadef, ← Real.sqrt_sq hγ.le]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hnR
    nlinarith
  have ha1 : a ≤ 1 := haγ.trans (min_le_right _ _)
  have haL : a ≤ 1 / (L * (1 + 1 / ε0)) :=
    haγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have haα : a ≤ b1lo * Bc / (8 * α) :=
    haγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hLa : L * a * (1 + 1 / ε0) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at haL; linarith
  have hLa1 : L * a ≤ 1 := by
    have : 0 ≤ L * a := by positivity
    have : 0 ≤ 1 / ε0 := by positivity
    nlinarith
  have hmassEq : L * a ^ 2 / 2 = M / n := by rw [ha2]; field_simp
  have hmass : L * a ^ 2 / 2 ≤ (1 - ε0) / n := by rw [hmassEq]
  -- lower bound
  have hadm := ramp_admissible hA hη hn1 ha0 ha1 hε0 hmass hLa
  have hlow := ramp_obj hA hη hα0.le hα1.le ha0 hLa1 ha1
  have hV : obj D α (fun θ => gfun L (1 - a) (D.cdf θ)) (fun θ => gfun L (1 - a) (D.cdf θ)) ≤
      Vhat D η α n 1 :=
    le_csSup (bdd_Vhat hα0.le hα1.le n 1) ⟨_, _, hadm, rfl⟩
  have hαa : α * (a / b1lo) ≤ Bc / 8 := by
    rw [le_div_iff₀ (by positivity)] at haα
    rw [mul_div_assoc', div_le_iff₀ hβ]; nlinarith
  have hcoef : (A + 3 * Bc / 4) / n ≤ (α * (D.hi - a / b1lo) + (1 - α)) * (L * a ^ 2 / 2) := by
    rw [hmassEq, mul_div_assoc', div_le_div_iff_of_pos_right hnpos]
    have e : (α * (D.hi - a / b1lo) + (1 - α)) * M = (A + Bc) * M - α * (a / b1lo) * M := by
      rw [hAdef, hBcdef]; ring
    rw [e]
    have e2 : (A + Bc) * M = A + Bc - Bc / 8 := by rw [hMdef, ← hε0']; ring
    have e3 : α * (a / b1lo) * M ≤ Bc / 8 := by
      have : M ≤ 1 := by rw [hMdef]; linarith
      have h0 : 0 ≤ α * (a / b1lo) := by positivity
      nlinarith
    linarith
  -- upper bound
  have hup := Valpha_le hA hη hα0.le hα1.le hn1 (B := 1 / 4) (by norm_num)
    (fun U hU => hwta n hnN1 U hU)
  have hδ0 : 0 < (A + 3 * Bc / 4) / (A + Bc / 4) := by positivity
  calc (A + 3 * Bc / 4) / (A + Bc / 4) * Valpha D η α n 1 (QE D n 1)
      ≤ (A + 3 * Bc / 4) / (A + Bc / 4) * ((α * D.hi + (1 - α) * (1 / 4)) / n) :=
        mul_le_mul_of_nonneg_left hup hδ0.le
    _ = (A + 3 * Bc / 4) / n := by
        rw [← hAdef, ← hBcdef]; field_simp
    _ ≤ _ := hcoef.trans (hlow.trans hV)

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

/-- the largest implementable utility for `Q` (formula (2) without the lowest-type cap) -/
noncomputable def Ubar (D : ValueDist) (η : ℝ) (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sInf ((fun t => Q t + η * (θ - t)) '' Icc D.lo θ)

variable {D : ValueDist} {η : ℝ} {Q : ℝ → ℝ}

lemma ubar_bdd (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ : ℝ} (hθ : θ ≤ D.hi) :
    BddBelow ((fun t => Q t + η * (θ - t)) '' Icc D.lo θ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have := hQ t ⟨ht.1, ht.2.trans hθ⟩
  have : 0 ≤ η * (θ - t) := mul_nonneg hη (by linarith [ht.2])
  simp only; linarith

lemma ubar_le (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ t : ℝ} (hθ : θ ≤ D.hi)
    (ht : t ∈ Icc D.lo θ) : Ubar D η Q θ ≤ Q t + η * (θ - t) :=
  csInf_le (ubar_bdd hη hQ hθ) ⟨t, ht, rfl⟩

lemma le_ubar {c θ : ℝ} (hθ : D.lo ≤ θ) (h : ∀ t ∈ Icc D.lo θ, c ≤ Q t + η * (θ - t)) :
    c ≤ Ubar D η Q θ :=
  le_csInf ⟨_, ⟨θ, ⟨hθ, le_rfl⟩, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

lemma ubar_nonneg (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) : 0 ≤ Ubar D η Q θ :=
  le_ubar hθ.1 (fun t ht => by
    have := hQ t ⟨ht.1, ht.2.trans hθ.2⟩
    have : 0 ≤ η * (θ - t) := mul_nonneg hη (by linarith [ht.2])
    linarith)

lemma ubar_le_Q (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) : Ubar D η Q θ ≤ Q θ := by
  have := ubar_le hη hQ hθ.2 ⟨hθ.1, le_rfl⟩
  simpa using this

lemma ubar_lip (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ θ' : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) (hθ' : θ' ≤ D.hi) (hle : θ ≤ θ') :
    Ubar D η Q θ' ≤ Ubar D η Q θ + η * (θ' - θ) := by
  have : Ubar D η Q θ' - η * (θ' - θ) ≤ Ubar D η Q θ := by
    apply le_ubar hθ.1
    intro t ht
    have := ubar_le hη hQ hθ' ⟨ht.1, ht.2.trans hle⟩
    linarith
  linarith

lemma ubar_mono (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ)
    (hmono : MonotoneOn Q (Icc D.lo D.hi)) {θ θ' : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) (hθ' : θ' ≤ D.hi) (hle : θ ≤ θ') :
    Ubar D η Q θ ≤ Ubar D η Q θ' := by
  apply le_ubar (hθ.1.trans hle)
  intro t ht
  rcases le_total t θ with htθ | htθ
  · have := ubar_le hη hQ hθ.2 ⟨ht.1, htθ⟩
    have : η * (θ - t) ≤ η * (θ' - t) := mul_le_mul_of_nonneg_left (by linarith) hη
    linarith
  · have h1 := ubar_le_Q hη hQ hθ
    have h2 := hmono hθ ⟨ht.1, ht.2.trans hθ'⟩ htθ
    have : 0 ≤ η * (θ' - t) := mul_nonneg hη (by linarith [ht.2])
    linarith

lemma ubar_affine (hη : 0 < η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ)
    (hmono : MonotoneOn Q (Icc D.lo D.hi)) {θ θ' : ℝ} (hθ : θ ∈ Icc D.lo D.hi)
    (hθ' : θ' ≤ D.hi) (hle : θ ≤ θ') (hgap : η * (θ' - θ) < Q θ - Ubar D η Q θ) :
    Ubar D η Q θ' = Ubar D η Q θ + η * (θ' - θ) := by
  apply le_antisymm (ubar_lip hη.le hQ hθ hθ' hle)
  apply le_ubar (hθ.1.trans hle)
  intro t ht
  rcases le_total t θ with htθ | htθ
  · have := ubar_le hη.le hQ hθ.2 ⟨ht.1, htθ⟩
    linarith
  · have h2 := hmono hθ ⟨ht.1, ht.2.trans hθ'⟩ htθ
    have : 0 ≤ η * (θ' - t) := mul_nonneg hη.le (by linarith [ht.2])
    linarith

lemma ubar_deriv (hη : 0 < η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ)
    (hmono : MonotoneOn Q (Icc D.lo D.hi)) {θ : ℝ} (hθ : θ ∈ Ico D.lo D.hi)
    (hlt : Ubar D η Q θ < Q θ) : HasDerivWithinAt (Ubar D η Q) η (Ici θ) θ := by
  set g := Q θ - Ubar D η Q θ with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set δ := min (g / η) (D.hi - θ) with hδ
  have hδ0 : 0 < δ := lt_min (div_pos hg0 hη) (by linarith [hθ.2])
  have haff : HasDerivWithinAt (fun x => Ubar D η Q θ + η * (x - θ)) η (Ici θ) θ := by
    have := ((hasDerivAt_id' θ).sub_const θ).const_mul η |>.const_add (Ubar D η Q θ)
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  apply haff.congr_of_eventuallyEq _ (by simp)
  have hmem : Ico θ (θ + δ) ∈ 𝓝[≥] θ := Ico_mem_nhdsGE (by linarith)
  filter_upwards [hmem] with x hx
  have hxhi : x ≤ D.hi := by
    have : δ ≤ D.hi - θ := min_le_right _ _
    linarith [hx.2]
  apply ubar_affine hη hQ hmono ⟨hθ.1, hθ.2.le⟩ hxhi hx.1
  have : x - θ < g / η := by
    have : δ ≤ g / η := min_le_left _ _
    linarith [hx.2]
  rw [lt_div_iff₀ hη] at this
  linarith

lemma ubar_IC (hη : 0 < η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ)
    (hmono : MonotoneOn Q (Icc D.lo D.hi)) : ICcond D η Q (Ubar D η Q) := by
  refine ⟨fun θ hθ θ' hθ' hle => ⟨?_, ?_⟩, fun θ hθ => ubar_le_Q hη.le hQ hθ,
    fun θ hθ h => ubar_deriv hη hQ hmono hθ h⟩
  · linarith [ubar_mono hη.le hQ hmono hθ hθ'.2 hle]
  · linarith [ubar_lip hη.le hQ hθ hθ'.2 hle]

lemma IC_le_ubar {U : ℝ → ℝ} (hIC : ICcond D η Q U) {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    U θ ≤ Ubar D η Q θ := by
  apply le_ubar hθ.1
  intro t ht
  have htI : t ∈ Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ.2⟩
  have h1 := (hIC.1 t htI θ hθ ht.2).2
  have h2 := hIC.2.1 t htI
  linarith

lemma IC_continuousOn {U : ℝ → ℝ} (hIC : ICcond D η Q U) : ContinuousOn U (Icc D.lo D.hi) := by
  have hlip : LipschitzOnWith (Real.toNNReal η) U (Icc D.lo D.hi) := by
    apply LipschitzOnWith.of_le_add_mul'
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · have h1 := (hIC.1 x hx y hy hxy).1
      have : 0 ≤ η * dist x y := by
        have h2 := (hIC.1 x hx y hy hxy).2
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        nlinarith
      linarith
    · have h2 := (hIC.1 y hy x hx hxy).2
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  exact hlip.continuousOn

lemma law_Icc_pos {a b : ℝ} (ha : D.lo ≤ a) (hab : a < b) (hb : b ≤ D.hi) :
    0 < D.law (Icc a b) := by
  rw [law_apply D measurableSet_Icc, inter_eq_left.2 (Icc_subset_Icc ha hb)]
  rw [lintegral_pos_iff_support (f := fun x => ENNReal.ofReal (D.f x))
    (ENNReal.measurable_ofReal.comp D.f_measurable)]
  have : Icc a b ⊆ Function.support (fun x => ENNReal.ofReal (D.f x)) := by
    intro x hx
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact D.f_pos x ⟨ha.trans hx.1, hx.2.trans hb⟩
  calc (0 : ENNReal) < volume (Icc a b) := by simp [hab]
    _ = (volume.restrict (Icc a b)) (Icc a b) := by simp
    _ ≤ (volume.restrict (Icc a b)) (Function.support fun x => ENNReal.ofReal (D.f x)) :=
        measure_mono this

lemma integral_pos_of_cont {g : ℝ → ℝ} (hg : ContinuousOn g (Icc D.lo D.hi))
    (hg0 : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ g θ) {θ0 : ℝ} (hθ0 : θ0 ∈ Icc D.lo D.hi) (hpos : 0 < g θ0)
    (hint : Integrable g D.law) : 0 < ∫ θ, g θ ∂D.law := by
  rw [integral_pos_iff_support_of_nonneg_ae ((ae_mem D).mono (fun θ hθ => hg0 θ hθ)) hint]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hg θ0 hθ0) (g θ0 / 2) (by linarith)
  set a := max D.lo (θ0 - δ / 2)
  set b := min D.hi (θ0 + δ / 2)
  have hab : a < b := by
    have := D.lo_lt_hi
    simp only [a, b, max_lt_iff, lt_min_iff]
    constructor <;> constructor <;> linarith [hθ0.1, hθ0.2]
  have hsub : Icc a b ⊆ Function.support g := by
    intro x hx
    have hxI : x ∈ Icc D.lo D.hi := ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have hd : dist x θ0 < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : θ0 - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
      have h2 : x ≤ θ0 + δ / 2 := hx.2.trans (min_le_right _ _)
      constructor <;> linarith
    have := hball hxI hd
    rw [Real.dist_eq, abs_lt] at this
    simp only [Function.mem_support]
    linarith [this.1]
  exact lt_of_lt_of_le (law_Icc_pos (le_max_left _ _) hab (min_le_left _ _)) (measure_mono hsub)

lemma Q_aesm {Q : ℝ → ℝ} (hmono : MonotoneOn Q (Icc D.lo D.hi)) :
    AEStronglyMeasurable Q D.law :=
  ((aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmono).mono_ac
    (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable

lemma Q_integrable {Q : ℝ → ℝ} (hmono : MonotoneOn Q (Icc D.lo D.hi))
    (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ ∧ Q θ ≤ 1) : Integrable Q D.law := by
  refine Integrable.of_bound (Q_aesm hmono) 1 ((ae_mem D).mono (fun θ hθ => ?_))
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hQ θ hθ]

lemma thetaQ_integrable {Q : ℝ → ℝ} (hmono : MonotoneOn Q (Icc D.lo D.hi))
    (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ ∧ Q θ ≤ 1) :
    Integrable (fun θ => θ * Q θ) D.law := by
  refine Integrable.of_bound ((measurable_id.aestronglyMeasurable).mul (Q_aesm hmono)) D.hi
    ((ae_mem D).mono (fun θ hθ => ?_))
  have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
  have := hQ θ hθ
  rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hθ.2]

lemma optimal_U_eq {α : ℝ} (hα1 : α < 1) (hη : 0 < η) {n k : ℕ} {U : ℝ → ℝ}
    (hopt : IsOptimal D η α n k Q U) : ∀ θ ∈ Icc D.lo D.hi, U θ = Ubar D η Q θ := by
  obtain ⟨⟨hQr, hmono, hcif, hIC⟩, hmax⟩ := hopt
  have hQ0 : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ := fun θ hθ => (hQr θ hθ).1
  have hIC' := ubar_IC hη hQ0 hmono
  have hadm : Admissible D η n k Q (Ubar D η Q) := ⟨hQr, hmono, hcif, hIC'⟩
  have hle := hmax Q (Ubar D η Q) hadm
  by_contra hne
  push Not at hne
  obtain ⟨θ0, hθ0, hne0⟩ := hne
  have hlt : U θ0 < Ubar D η Q θ0 := lt_of_le_of_ne (IC_le_ubar hIC hθ0) hne0
  have hUi := U_integrable hIC
  have hUbi := U_integrable hIC'
  have hTi := (thetaQ_integrable hmono hQr).const_mul α
  have hdiff : obj D α Q (Ubar D η Q) - obj D α Q U =
      (1 - α) * ∫ θ, (Ubar D η Q θ - U θ) ∂D.law := by
    unfold obj
    rw [← integral_const_mul, ← integral_sub]
    · congr 1; funext θ; ring
    · refine (hTi.add (hUbi.const_mul (1 - α))).congr (ae_of_all _ fun θ => ?_)
      simp only [Pi.add_apply]; ring
    · refine (hTi.add (hUi.const_mul (1 - α))).congr (ae_of_all _ fun θ => ?_)
      simp only [Pi.add_apply]; ring
  have hpos : 0 < ∫ θ, (Ubar D η Q θ - U θ) ∂D.law :=
    integral_pos_of_cont ((IC_continuousOn hIC').sub (IC_continuousOn hIC))
      (fun θ hθ => by linarith [IC_le_ubar hIC hθ]) hθ0 (by linarith) (hUbi.sub hUi)
  have : 0 < (1 - α) * ∫ θ, (Ubar D η Q θ - U θ) ∂D.law := mul_pos (by linarith) hpos
  linarith

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma affine_of_rderiv {U : ℝ → ℝ} {η a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn U (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt U η (Ici x) x) :
    ∀ y ∈ Icc a b, U y = U a + η * (y - a) := by
  set φ : ℝ → ℝ := fun x => U x - η * x with hφ
  have hφc : ContinuousOn φ (Icc a b) := hc.sub (continuousOn_const.mul continuousOn_id)
  have key : ∀ a' ∈ Ioo a b, ∀ y ∈ Icc a' b, φ y = φ a' := by
    intro a' ha' y hy
    have h := eq_of_has_deriv_right_eq (f := U) (g := fun x => U a' + η * (x - a'))
      (f' := fun _ => η) (a := a') (b := b)
      (fun x hx => hd x ⟨ha'.1.trans_le hx.1, hx.2⟩)
      (fun x _ => by
        have := ((hasDerivAt_id' x).sub_const a').const_mul η |>.const_add (U a')
        exact (this.congr_deriv (by ring)).hasDerivWithinAt)
      (hc.mono (Icc_subset_Icc ha'.1.le le_rfl)) (by fun_prop) (by ring) y hy
    simp only [hφ, h]; ring
  intro y hy
  rcases eq_or_lt_of_le hy.1 with hya | hya
  · subst hya; ring
  have hφy : φ y = φ a := by
    have h1 : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) := by
      have := (hφc a ⟨le_rfl, hab⟩).mono_of_mem_nhdsWithin
        (s := Ioi a) (mem_of_superset (Ioo_mem_nhdsGT (hya.trans_le hy.2)) Ioo_subset_Icc_self)
      exact this.tendsto
    have h2 : Tendsto φ (𝓝[>] a) (𝓝 (φ y)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hya] with a' ha'
      exact key a' ⟨ha'.1, ha'.2.trans_le hy.2⟩ y ⟨ha'.2.le, hy.2⟩
    exact tendsto_nhds_unique h2 h1
  simp only [hφ] at hφy
  linarith

lemma setIntegral_cdf_lin {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) {t : ℝ}
    (ht : t ∈ Icc D.lo D.hi) :
    ∫ θ in Icc t D.hi, (D.cdf θ - D.cdf t) ∂D.law = (1 - D.cdf t) ^ 2 / 2 := by
  rw [subst D (f_continuousOn D hA) (fun u => u - D.cdf t) (by fun_prop) ht.1 ht.2 le_rfl, cdf_hi]
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id]
  simp; ring

/-- the convergence half of Theorem 2: an optimal contest of the form of Proposition 1 has its
no-tension cutoff within `√(2β̄₁/(ηβ̲₁² n))` of `θ̄`. -/
lemma cutoff_bound {b1lo b1hi b2 η α : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) {Q U : ℝ → ℝ} {t1 t2 : ℝ}
    (hopt : IsOptimal D η α n 1 Q U) (hform : PropOneForm D η n 1 Q U t1 t2) :
    (D.hi - t1) ^ 2 ≤ 2 * b1hi / (η * b1lo ^ 2 * n) := by
  have hβ : 0 < b1lo := hA.1
  have hB : 0 < b1hi := hA.2.1
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hlo1, h12, h2hi, -, hNE, hEff⟩ := hform
  have ht1 : t1 ∈ Icc D.lo D.hi := ⟨hlo1, h12.trans h2hi⟩
  obtain ⟨⟨hQr, hmono, hcif, hIC⟩, hmax⟩ := hopt
  have hUc := IC_continuousOn hIC
  -- U is affine with slope η on [t1, hi]
  have haff1 := affine_of_rderiv h12 (hUc.mono (Icc_subset_Icc hlo1 h2hi))
    (fun x hx => (hNE.1 x hx).2)
  have haff2 := affine_of_rderiv h2hi (hUc.mono (Icc_subset_Icc (hlo1.trans h12) le_rfl))
    (fun x hx => (hEff x hx).2.2)
  have haff : ∀ y ∈ Icc t1 D.hi, U y = U t1 + η * (y - t1) := by
    intro y hy
    rcases le_total y t2 with hy2 | hy2
    · exact haff1 y ⟨hy.1, hy2⟩
    · rw [haff2 y ⟨hy2, hy.2⟩, haff1 t2 ⟨h12, le_rfl⟩]; ring
  have hU0 : 0 ≤ U t1 := by
    rw [optimal_U_eq hα1 hη ⟨⟨hQr, hmono, hcif, hIC⟩, hmax⟩ t1 ht1]
    exact ubar_nonneg hη.le (fun θ hθ => (hQr θ hθ).1) ht1
  have hBf : ∀ x ∈ Icc D.lo D.hi, D.f x ≤ b1hi := fun x hx => (hA.2.2.2 x hx).2.1
  have hβf : ∀ x ∈ Icc D.lo D.hi, b1lo ≤ D.f x := fun x hx => (hA.2.2.2 x hx).1
  set c1 := D.cdf t1 with hc1
  have hQge : ∀ θ ∈ Icc t1 D.hi, (η / b1hi) * (D.cdf θ - c1) ≤ Q θ := by
    intro θ hθ
    have h1 := cdf_sub_le D hBf hlo1 hθ.1 hθ.2
    have h2 : (η / b1hi) * (D.cdf θ - c1) ≤ η * (θ - t1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB]; nlinarith
    have h3 := haff θ hθ
    have h4 := hIC.2.1 θ ⟨hlo1.trans hθ.1, hθ.2⟩
    linarith
  have hint1 : ∫ θ in Icc t1 D.hi, (η / b1hi) * (D.cdf θ - c1) ∂D.law =
      (η / b1hi) * ((1 - c1) ^ 2 / 2) := by
    rw [integral_const_mul, setIntegral_cdf_lin hA ht1]
  have hmono_int : ∫ θ in Icc t1 D.hi, (η / b1hi) * (D.cdf θ - c1) ∂D.law ≤
      ∫ θ in Icc t1 D.hi, Q θ ∂D.law := by
    apply setIntegral_mono_on _ (Q_integrable hmono hQr).integrableOn measurableSet_Icc hQge
    exact (integrable_comp_cdf D (fun u => (η / b1hi) * (u - c1)) (by fun_prop)).integrableOn
  have hcum : ∫ θ in Icc t1 D.hi, Q θ ∂D.law ≤ 1 / n := by
    have h1 := hcif t1 ht1
    rw [cum_QE hA hn ht1] at h1
    unfold cumAlloc at h1
    have : 0 ≤ c1 ^ n := pow_nonneg (cdf_nonneg D _) _
    calc ∫ θ in Icc t1 D.hi, Q θ ∂D.law ≤ (1 - c1 ^ n) / n := h1
      _ ≤ 1 / n := by apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  have hsq : (1 - c1) ^ 2 ≤ 2 * b1hi / (η * n) := by
    have h := hint1 ▸ hmono_int.trans hcum
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hnpos] at h
    field_simp at h
    nlinarith
  have hgap : b1lo * (D.hi - t1) ≤ 1 - c1 := by
    have := cdf_sub_ge D hβf hlo1 (h12.trans h2hi) le_rfl
    rw [cdf_hi] at this; exact this
  have hnn : 0 ≤ D.hi - t1 := by linarith
  have h4 : (b1lo * (D.hi - t1)) ^ 2 ≤ (1 - c1) ^ 2 := pow_le_pow_left₀ (by positivity) hgap 2
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hsq
  have h5 : (b1lo * (D.hi - t1)) ^ 2 * (η * n) ≤ (1 - c1) ^ 2 * (η * n) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  have e : (D.hi - t1) ^ 2 * (η * b1lo ^ 2 * n) = (b1lo * (D.hi - t1)) ^ 2 * (η * n) := by ring
  linarith

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

instance nullSingleton (D : ValueDist) : NullSingletonClass D.law := ⟨fun x => by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)⟩

lemma law_null_of_disjoint {s : Set ℝ} (hs : Disjoint s (Icc D.lo D.hi)) : D.law s = 0 :=
  measure_mono_null (fun x hx hxI => hs.ne_of_mem hx hxI rfl) (law_compl D)

lemma iic_eq_interval {φ : ℝ → ℝ} (hφ : Integrable φ D.law) (x : ℝ) :
    ∫ θ in Iic x, φ θ ∂D.law = ∫ θ in (D.lo - 1)..x, φ θ ∂D.law := by
  have hnull : D.law (Iic (D.lo - 1)) = 0 :=
    law_null_of_disjoint (Set.disjoint_left.2 fun y hy hyI => by
      have := hy.out; have := hyI.1; linarith)
  rcases le_total (D.lo - 1) x with h | h
  · rw [intervalIntegral.integral_of_le h, ← Iic_union_Ioc_eq_Iic h,
      setIntegral_union (Set.disjoint_left.2 fun y hy hy' => by
        have := hy.out; have := hy'.1; linarith) measurableSet_Ioc hφ.integrableOn hφ.integrableOn,
      setIntegral_measure_zero _ hnull, zero_add]
  · rw [intervalIntegral.integral_of_ge h, setIntegral_measure_zero _
      (measure_mono_null (Iic_subset_Iic.2 h) hnull),
      setIntegral_measure_zero _ (measure_mono_null (fun y hy => (Ioc_subset_Iic_self hy)) hnull)]
    simp

lemma primitive_continuous {φ : ℝ → ℝ} (hφ : Integrable φ D.law) :
    Continuous (fun x => ∫ θ in Iic x, φ θ ∂D.law) := by
  have : (fun x => ∫ θ in Iic x, φ θ ∂D.law) = fun x => ∫ θ in (D.lo - 1)..x, φ θ ∂D.law := by
    funext x; exact iic_eq_interval hφ x
  rw [this]
  exact hφ.continuous_primitive _

lemma cdf_eq_setIntegral (x : ℝ) : D.cdf x = ∫ θ in Iic x, (1 : ℝ) ∂D.law := by
  rw [setIntegral_const, smul_eq_mul, mul_one]
  rfl

lemma cdf_continuous : Continuous D.cdf := by
  have : D.cdf = fun x => ∫ θ in Iic x, (1 : ℝ) ∂D.law := funext cdf_eq_setIntegral
  rw [this]
  exact primitive_continuous (integrable_const 1)

/-! ## The efficient rule -/

lemma QE_continuous (n k : ℕ) : Continuous (QE D n k) := by
  unfold QE
  have := cdf_continuous (D := D)
  fun_prop

lemma QE_nonneg (n k : ℕ) (θ : ℝ) : 0 ≤ QE D n k θ := by
  unfold QE
  apply Finset.sum_nonneg
  intro j _
  have h1 := cdf_nonneg D θ
  have h2 := cdf_le_one D θ
  have : 0 ≤ 1 - D.cdf θ := by linarith
  positivity

lemma QE_lo {n k : ℕ} (hkn : k < n) : QE D n k D.lo = 0 := by
  unfold QE
  apply Finset.sum_eq_zero
  intro j hj
  rw [cdf_lo, zero_pow (by have := Finset.mem_range.1 hj; omega)]
  simp

lemma QE_hi {n k : ℕ} (hk : 1 ≤ k) : QE D n k D.hi = 1 := by
  unfold QE
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [cdf_hi]
  · intro j _
    simp [cdf_hi]

lemma QE_monotoneOn {n k : ℕ} (hkn : k < n) (hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)) :
    MonotoneOn (QE D n k) (Icc D.lo D.hi) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with hlx | hlx
  · rw [← hlx, QE_lo hkn]; exact QE_nonneg n k y
  · exact hconv.le_right_of_left_le'' (left_mem_Icc.2 D.lo_lt_hi.le) hy hlx hxy
      (by rw [QE_lo hkn]; exact QE_nonneg n k x)

lemma QE_le_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)) {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    QE D n k θ ≤ 1 := by
  rw [← QE_hi (D := D) hk]
  exact QE_monotoneOn hkn hconv hθ (right_mem_Icc.2 D.lo_lt_hi.le) hθ.2

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-- Stieltjes–Fubini (summation by parts against the law). -/
lemma stieltjes_fubini (W : StieltjesFunction ℝ) {h : ℝ → ℝ} (hh : Integrable h D.law) :
    ∫ θ, W θ * h θ ∂D.law = W D.lo * ∫ θ, h θ ∂D.law +
      ∫ x in Ioc D.lo D.hi, (∫ θ in Ici x, h θ ∂D.law) ∂W.measure := by
  set ν := W.measure.restrict (Ioc D.lo D.hi) with hν
  haveI : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ, W.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hW : ∀ θ ∈ Icc D.lo D.hi,
      W θ = W D.lo + ∫ x, (Iic θ).indicator (fun _ => (1 : ℝ)) x ∂ν := by
    intro θ hθ
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one, hν,
      Measure.real, Measure.restrict_apply measurableSet_Iic]
    have : Iic θ ∩ Ioc D.lo D.hi = Ioc D.lo θ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hθ.2⟩
    rw [this, W.measure_Ioc,
      ENNReal.toReal_ofReal (by linarith [W.mono hθ.1])]
    ring
  have hmeasS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  have hF : Integrable (Function.uncurry fun x θ => (Ici x).indicator h θ) (ν.prod D.law) := by
    have : (Function.uncurry fun x θ => (Ici x).indicator h θ) =
        {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => h p.2) := by
      funext p
      simp only [Function.uncurry, indicator, mem_Ici, mem_ofPred_eq]
    rw [this]
    exact (hh.comp_snd ν).indicator hmeasS
  calc ∫ θ, W θ * h θ ∂D.law
      = ∫ θ, (W D.lo * h θ + ∫ x, (Ici x).indicator h θ ∂ν) ∂D.law := by
        apply integral_congr_ae
        filter_upwards [ae_mem D] with θ hθ
        rw [hW θ hθ, add_mul, ← integral_mul_const]
        congr 1
        congr 1
        funext x
        by_cases hx : x ≤ θ
        · simp [indicator, hx]
        · simp [indicator, hx]
    _ = W D.lo * ∫ θ, h θ ∂D.law + ∫ θ, ∫ x, (Ici x).indicator h θ ∂ν ∂D.law := by
        have h2 : Integrable (fun θ => ∫ x, (Ici x).indicator h θ ∂ν) D.law := hF.integral_prod_right
        rw [integral_add (hh.const_mul _) h2, integral_const_mul]
    _ = _ := by
        rw [← integral_integral_swap hF]
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        rw [integral_indicator measurableSet_Ici]

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma aesm_of_contOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc D.lo D.hi)) :
    AEStronglyMeasurable g D.law :=
  (hg.aestronglyMeasurable measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)

lemma integrable_of_bdd {g : ℝ → ℝ} (hg : AEStronglyMeasurable g D.law) (B : ℝ)
    (hB : ∀ θ ∈ Icc D.lo D.hi, |g θ| ≤ B) : Integrable g D.law :=
  Integrable.of_bound hg B ((ae_mem D).mono fun θ hθ => by rw [Real.norm_eq_abs]; exact hB θ hθ)

lemma integrable_of_contOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc D.lo D.hi)) :
    Integrable g D.law := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact integrable_of_bdd (aesm_of_contOn hg) B (fun θ hθ => by
    have := hB θ hθ; rwa [Real.norm_eq_abs] at this)

/-! ## The multiplier weight `M` and the reduced weight `c` -/

/-- the cumulative CIF multiplier -/
noncomputable def Mw (α s m θ : ℝ) : ℝ := if θ < s then α * θ + (1 - α) else max m (α * θ)

/-- the weight of `U` in the reduced Lagrangian -/
noncomputable def cw (α s m θ : ℝ) : ℝ := α * θ - Mw α s m θ + (1 - α)

lemma cw_of_lt {α s m θ : ℝ} (h : θ < s) : cw α s m θ = 0 := by
  simp only [cw, Mw, h, if_true]; ring

lemma cw_of_ge {α s m θ : ℝ} (h : s ≤ θ) : cw α s m θ = (1 - α) - max (m - α * θ) 0 := by
  simp only [cw, Mw, not_lt.2 h, if_false]
  rcases le_total m (α * θ) with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h1, max_eq_left (by linarith)]; ring

lemma Mw_sub_nonneg {α s m θ : ℝ} (hα1 : α < 1) : 0 ≤ Mw α s m θ - α * θ := by
  unfold Mw; split_ifs
  · linarith
  · linarith [le_max_right m (α * θ)]

lemma Mw_measurable (α s m : ℝ) : Measurable (Mw α s m) := by
  unfold Mw
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) (by fun_prop)

lemma cw_measurable (α s m : ℝ) : Measurable (cw α s m) := by
  unfold cw; have := Mw_measurable α s m; fun_prop

lemma Mw_mono {α s m : ℝ} (hα : 0 ≤ α) (hJ : α * s + (1 - α) ≤ m) : Monotone (Mw α s m) := by
  intro x y hxy
  unfold Mw
  by_cases hx : x < s <;> by_cases hy : y < s <;> simp only [hx, hy, if_true, if_false]
  · nlinarith
  · exact le_trans (by nlinarith) (le_max_left m _)
  · exact absurd (lt_of_le_of_lt hxy hy) hx
  · exact max_le_max le_rfl (by nlinarith)

lemma Mw_rightCont {α s m : ℝ} (x : ℝ) : ContinuousWithinAt (Mw α s m) (Ici x) x := by
  by_cases hx : x < s
  · have h1 : ContinuousWithinAt (fun θ => α * θ + (1 - α)) (Ici x) x := by fun_prop
    refine h1.congr_of_eventuallyEq ?_ (by simp [Mw, hx])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with θ hθ
    simp [Mw, hθ.out]
  · have h1 : ContinuousWithinAt (fun θ => max m (α * θ)) (Ici x) x := by fun_prop
    refine h1.congr (fun θ hθ => ?_) (by simp [Mw, hx])
    have : ¬ θ < s := fun h => hx (lt_of_le_of_lt hθ.out h)
    simp [Mw, this]

/-- the multiplier as a Stieltjes function -/
noncomputable def MwS {α s m : ℝ} (hα : 0 ≤ α) (hJ : α * s + (1 - α) ≤ m) :
    StieltjesFunction ℝ where
  toFun := Mw α s m
  mono' := Mw_mono hα hJ
  right_continuous' := Mw_rightCont

/-! ## The utility gap `G` -/

noncomputable def clampS (a b θ : ℝ) : ℝ := min (max θ a) b

lemma clampS_mem {a b θ : ℝ} (hab : a ≤ b) : clampS a b θ ∈ Icc a b :=
  ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩

lemma clampS_of_mem {a b θ : ℝ} (h : θ ∈ Icc a b) : clampS a b θ = θ := by
  simp [clampS, max_eq_left h.1, min_eq_left h.2]

lemma clampS_of_le {a b θ : ℝ} (hab : a ≤ b) (h : θ ≤ a) : clampS a b θ = a := by
  simp [clampS, max_eq_right h, min_eq_left hab]

lemma clampS_mono (a b : ℝ) : Monotone (clampS a b) := fun _ _ h =>
  min_le_min_right _ (max_le_max_right _ h)

lemma clampS_cont (a b : ℝ) : Continuous (clampS a b) := by unfold clampS; fun_prop

/-- `G(θ) = η(θ − s) − (U θ − U s)` on `[s, θ̄]`, constant outside. -/
noncomputable def Gw (η s hi : ℝ) (U : ℝ → ℝ) (θ : ℝ) : ℝ :=
  η * (clampS s hi θ - s) - (U (clampS s hi θ) - U s)

section G
variable {η s : ℝ} {Q U : ℝ → ℝ}

lemma Gw_mono (hIC : ICcond D η Q U) (hs : s ∈ Icc D.lo D.hi) : Monotone (Gw η s D.hi U) := by
  intro x y hxy
  have hx := clampS_mem (θ := x) hs.2
  have hy := clampS_mem (θ := y) hs.2
  have hxyc := clampS_mono s D.hi hxy
  have h := hIC.1 _ ⟨hs.1.trans hx.1, hx.2⟩ _ ⟨hs.1.trans hy.1, hy.2⟩ hxyc
  unfold Gw; linarith [h.2]

lemma Gw_cont (hIC : ICcond D η Q U) (hs : s ∈ Icc D.lo D.hi) : Continuous (Gw η s D.hi U) := by
  have hU : Continuous (fun θ => U (clampS s D.hi θ)) :=
    (IC_continuousOn hIC).comp_continuous (clampS_cont _ _)
      (fun θ => ⟨hs.1.trans (clampS_mem hs.2).1, (clampS_mem hs.2).2⟩)
  unfold Gw
  exact ((continuous_const.mul ((clampS_cont s D.hi).sub continuous_const))).sub
    (hU.sub continuous_const)

noncomputable def GwS (hIC : ICcond D η Q U) (hs : s ∈ Icc D.lo D.hi) : StieltjesFunction ℝ where
  toFun := Gw η s D.hi U
  mono' := Gw_mono hIC hs
  right_continuous' := fun x => (Gw_cont hIC hs).continuousWithinAt

lemma Gw_of_le (hs : s ∈ Icc D.lo D.hi) {θ : ℝ} (h : θ ≤ s) : Gw η s D.hi U θ = 0 := by
  simp [Gw, clampS_of_le hs.2 h]

lemma Gw_of_mem {θ : ℝ} (h : θ ∈ Icc s D.hi) : Gw η s D.hi U θ = η * (θ - s) - (U θ - U s) := by
  simp [Gw, clampS_of_mem h]

end G

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma zero_admissible {η : ℝ} (hη : 0 ≤ η) {n k : ℕ} :
    Admissible D η n k (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun θ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ _ => le_rfl, ?_, ?_⟩
  · intro θ _
    unfold cumAlloc
    simp only [integral_zero]
    exact setIntegral_nonneg measurableSet_Icc (fun t _ => QE_nonneg n k t)
  · refine ⟨fun θ _ θ' _ h => ⟨by simp, by simp only [sub_self]; nlinarith⟩, fun _ _ => le_rfl,
      fun _ _ h => absurd h (lt_irrefl _)⟩

lemma ubar_admissible {η : ℝ} (hη : 0 < η) {n k : ℕ} {Q U : ℝ → ℝ}
    (h : Admissible D η n k Q U) : Admissible D η n k Q (Ubar D η Q) :=
  ⟨h.1, h.2.1, h.2.2.1, ubar_IC hη (fun θ hθ => (h.1 θ hθ).1) h.2.1⟩

lemma obj_ubar_ge {η α : ℝ} (hα1 : α ≤ 1) {n k : ℕ} {Q U : ℝ → ℝ} (hη : 0 < η)
    (h : Admissible D η n k Q U) : obj D α Q U ≤ obj D α Q (Ubar D η Q) := by
  unfold obj
  have hQi := thetaQ_integrable h.2.1 h.1
  have hUi := U_integrable h.2.2.2
  have hWi := U_integrable (ubar_admissible hη h).2.2.2
  apply integral_mono_ae
  · exact ((hQi.const_mul α).congr (Eventually.of_forall fun θ => by ring)).add
      (hUi.const_mul (1 - α))
  · exact ((hQi.const_mul α).congr (Eventually.of_forall fun θ => by ring)).add
      (hWi.const_mul (1 - α))
  · filter_upwards [ae_mem D] with θ hθ
    have := IC_le_ubar h.2.2.2 hθ
    have : (1 - α) * U θ ≤ (1 - α) * Ubar D η Q θ := mul_le_mul_of_nonneg_left this (by linarith)
    linarith

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-- Helly selection along a subsequence of a given strictly monotone index map. -/
lemma helly_two (f g : ℕ → ℝ → ℝ) (hf : ∀ m, MonotoneOn (f m) (Icc D.lo D.hi))
    (hg : ∀ m, MonotoneOn (g m) (Icc D.lo D.hi))
    (hfB : ∀ m, ∀ t ∈ Icc D.lo D.hi, |f m t| ≤ 1) (hgB : ∀ m, ∀ t ∈ Icc D.lo D.hi, |g m t| ≤ 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ t ∈ Icc D.lo D.hi, ∃ L, Tendsto (fun j => f (ψ j) t) atTop (𝓝 L)) ∧
      (∀ t ∈ Icc D.lo D.hi, ∃ L, Tendsto (fun j => g (ψ j) t) atTop (𝓝 L)) := by
  obtain ⟨φ1, hφ1, h1⟩ := ScreeningFrontiers.helly_selection_on (Icc D.lo D.hi) f 1 hf hfB
  obtain ⟨φ2, hφ2, h2⟩ := ScreeningFrontiers.helly_selection_on (Icc D.lo D.hi)
    (fun m => g (φ1 m)) 1 (fun m => hg _) (fun m => hgB _)
  refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, fun t ht => ?_, fun t ht => h2 t ht⟩
  obtain ⟨L, hL⟩ := h1 t ht
  exact ⟨L, hL.comp hφ2.tendsto_atTop⟩

/-- the pointwise limit on `Θ` (zero outside) -/
noncomputable def limOn (D : ValueDist) (f : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Icc D.lo D.hi then limUnder atTop (fun j => f j t) else 0

lemma limOn_tendsto {f : ℕ → ℝ → ℝ} (h : ∀ t ∈ Icc D.lo D.hi, ∃ L, Tendsto (fun j => f j t) atTop (𝓝 L))
    {t : ℝ} (ht : t ∈ Icc D.lo D.hi) : Tendsto (fun j => f j t) atTop (𝓝 (limOn D f t)) := by
  unfold limOn; rw [if_pos ht]; exact tendsto_nhds_limUnder (h t ht)

theorem optimal_exists {n k : ℕ} {η α : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Ioo (0 : ℝ) 1) : ∃ Q U : ℝ → ℝ, IsOptimal D η α n k Q U := by
  have hα0 := hα.1
  have hα1 := hα.2
  set S := {v | ∃ Q U, Admissible D η n k Q U ∧ obj D α Q U = v} with hS
  have hSne : S.Nonempty := ⟨_, _, _, zero_admissible hη.le, rfl⟩
  have hSbdd : BddAbove S := ⟨α * D.hi + (1 - α), by
    rintro v ⟨Q, U, hadm, rfl⟩; exact obj_le hα0.le hα1.le hadm⟩
  set V := sSup S
  have hseq : ∀ m : ℕ, ∃ Q U, Admissible D η n k Q U ∧ V - 1 / ((m : ℝ) + 1) < obj D α Q U := by
    intro m
    obtain ⟨v, ⟨Q, U, hadm, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hSne
      (show V - 1 / ((m : ℝ) + 1) < V by
        have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith)
    exact ⟨Q, U, hadm, hv⟩
  choose Qs Us hadm hobj using hseq
  set W : ℕ → ℝ → ℝ := fun m => Ubar D η (Qs m) with hW
  have hadmW : ∀ m, Admissible D η n k (Qs m) (W m) := fun m => ubar_admissible hη (hadm m)
  have hobjW : ∀ m : ℕ, V - 1 / ((m : ℝ) + 1) < obj D α (Qs m) (W m) := fun m =>
    lt_of_lt_of_le (hobj m) (obj_ubar_ge hα1.le hη (hadm m))
  have hQ01 : ∀ m, ∀ t ∈ Icc D.lo D.hi, 0 ≤ Qs m t ∧ Qs m t ≤ 1 := fun m => (hadm m).1
  have hW01 : ∀ m, ∀ t ∈ Icc D.lo D.hi, 0 ≤ W m t ∧ W m t ≤ 1 := fun m t ht =>
    ⟨ubar_nonneg hη.le (fun θ hθ => (hQ01 m θ hθ).1) ht,
      (ubar_le_Q hη.le (fun θ hθ => (hQ01 m θ hθ).1) ht).trans (hQ01 m t ht).2⟩
  obtain ⟨ψ, hψ, hQc, hWc⟩ := helly_two (D := D) Qs W (fun m => (hadm m).2.1)
    (fun m x hx y hy hxy => ubar_mono hη.le (fun θ hθ => (hQ01 m θ hθ).1) (hadm m).2.1 hx hy.2 hxy)
    (fun m t ht => by rw [abs_le]; constructor <;> linarith [hQ01 m t ht])
    (fun m t ht => by rw [abs_le]; constructor <;> linarith [hW01 m t ht])
  set Q := limOn D (fun j => Qs (ψ j)) with hQ
  set U := limOn D (fun j => W (ψ j)) with hU
  have hQt : ∀ t ∈ Icc D.lo D.hi, Tendsto (fun j => Qs (ψ j) t) atTop (𝓝 (Q t)) :=
    fun t ht => limOn_tendsto hQc ht
  have hUt : ∀ t ∈ Icc D.lo D.hi, Tendsto (fun j => W (ψ j) t) atTop (𝓝 (U t)) :=
    fun t ht => limOn_tendsto hWc ht
  -- properties of the limit
  have hQr : ∀ t ∈ Icc D.lo D.hi, 0 ≤ Q t ∧ Q t ≤ 1 := fun t ht =>
    ⟨ge_of_tendsto' (hQt t ht) (fun j => (hQ01 _ t ht).1),
      le_of_tendsto' (hQt t ht) (fun j => (hQ01 _ t ht).2)⟩
  have hQm : MonotoneOn Q (Icc D.lo D.hi) := fun x hx y hy hxy =>
    le_of_tendsto_of_tendsto' (hQt x hx) (hQt y hy) (fun j => (hadm _).2.1 hx hy hxy)
  have hUQ : ∀ t ∈ Icc D.lo D.hi, U t ≤ Q t := fun t ht =>
    le_of_tendsto_of_tendsto' (hUt t ht) (hQt t ht) (fun j => (hadmW _).2.2.2.2.1 t ht)
  have hUlip : ∀ x ∈ Icc D.lo D.hi, ∀ y ∈ Icc D.lo D.hi, x ≤ y → U y - U x ≤ η * (y - x) :=
    fun x hx y hy hxy => le_of_tendsto' ((hUt y hy).sub (hUt x hx))
      (fun j => ((hadmW _).2.2.2.1 x hx y hy hxy).2)
  have hUcont : ContinuousOn U (Icc D.lo D.hi) := by
    have hlip : LipschitzOnWith (Real.toNNReal η) U (Icc D.lo D.hi) := by
      apply LipschitzOnWith.of_le_add_mul'
      intro x hx y hy
      rcases le_total x y with h | h
      · have h2 : 0 ≤ U y - U x := ge_of_tendsto' ((hUt y hy).sub (hUt x hx))
          (fun j => ((hadmW _).2.2.2.1 x hx y hy h).1)
        have : 0 ≤ η * dist x y := mul_nonneg hη.le dist_nonneg
        linarith
      · have h1 := hUlip y hy x hx h
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    exact hlip.continuousOn
  -- feasibility of the limit
  have hcif : CIF D n k Q := by
    intro θ hθ
    have hlim : Tendsto (fun j => cumAlloc D (Qs (ψ j)) θ) atTop (𝓝 (cumAlloc D Q θ)) := by
      unfold cumAlloc
      apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      · exact fun j => (Q_aesm (hadm _).2.1).restrict
      · exact integrable_const _
      · intro j
        filter_upwards [ae_restrict_of_ae (ae_mem D)] with t ht
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hQ01 (ψ j) t ht]
      · filter_upwards [ae_restrict_of_ae (ae_mem D)] with t ht
        exact hQt t ht
    exact le_of_tendsto' hlim (fun j => (hadm _).2.2.1 θ hθ)
  -- objective of the limit
  have hobjlim : Tendsto (fun j => obj D α (Qs (ψ j)) (W (ψ j))) atTop (𝓝 (obj D α Q U)) := by
    unfold obj
    apply tendsto_integral_of_dominated_convergence (fun _ => α * (|D.lo| + |D.hi|) + (1 - α))
    · intro j
      exact (((thetaQ_integrable (hadm _).2.1 (hQ01 _)).const_mul α).congr
        (Eventually.of_forall fun θ => by ring)).add
        ((U_integrable (hadmW _).2.2.2).const_mul (1 - α)) |>.aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [ae_mem D] with t ht
      have h1 := hQ01 (ψ j) t ht
      have h2 := hW01 (ψ j) t ht
      have h3 : |t| ≤ |D.lo| + |D.hi| := by
        rw [abs_le]; constructor <;> cases abs_cases D.lo <;> cases abs_cases D.hi <;>
          linarith [ht.1, ht.2]
      have h4 : |α * t * Qs (ψ j) t| ≤ α * (|D.lo| + |D.hi|) := by
        rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_nonneg h1.1]
        calc α * |t| * Qs (ψ j) t ≤ α * (|D.lo| + |D.hi|) * 1 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h3 hα0.le) h1.2 h1.1
              positivity
          _ = _ := by ring
      have h5 : |(1 - α) * W (ψ j) t| ≤ 1 - α := by
        rw [abs_mul, abs_of_pos (by linarith), abs_of_nonneg h2.1]
        nlinarith
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by linarith)
    · filter_upwards [ae_mem D] with t ht
      exact ((hQt t ht).const_mul (α * t)).add ((hUt t ht).const_mul (1 - α))
  -- the value is attained
  have hV : V ≤ obj D α Q U := by
    have hlow : Tendsto (fun j => V - 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 V) := by
      have : Tendsto (fun j => 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
      simpa using tendsto_const_nhds.sub this
    exact le_of_tendsto_of_tendsto' hlow hobjlim (fun j => (hobjW (ψ j)).le)
  have hadmQ : Admissible D η n k Q (Ubar D η Q) :=
    ⟨hQr, hQm, hcif, ubar_IC hη (fun θ hθ => (hQr θ hθ).1) hQm⟩
  have hUle : obj D α Q U ≤ obj D α Q (Ubar D η Q) := by
    unfold obj
    have hQi := thetaQ_integrable hQm hQr
    have hUi : Integrable U D.law := integrable_of_contOn hUcont
    have hWi := U_integrable hadmQ.2.2.2
    apply integral_mono_ae
    · exact ((hQi.const_mul α).congr (Eventually.of_forall fun θ => by ring)).add
        (hUi.const_mul (1 - α))
    · exact ((hQi.const_mul α).congr (Eventually.of_forall fun θ => by ring)).add
        (hWi.const_mul (1 - α))
    · filter_upwards [ae_mem D] with θ hθ
      have : U θ ≤ Ubar D η Q θ := by
        apply le_ubar hθ.1
        intro t ht
        have htI : t ∈ Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ.2⟩
        have := hUlip t htI θ hθ ht.2
        have := hUQ t htI
        linarith
      have : (1 - α) * U θ ≤ (1 - α) * Ubar D η Q θ :=
        mul_le_mul_of_nonneg_left this (by linarith)
      linarith
  refine ⟨Q, Ubar D η Q, hadmQ, fun Q' U' h' => ?_⟩
  have : obj D α Q' U' ≤ V := le_csSup hSbdd ⟨Q', U', h', rfl⟩
  linarith

end SMInfra

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : ∃ Q U : ℝ → ℝ, StratMisrep.IsOptimal D η α n k Q U :=
  SMInfra.optimal_exists hk hkn hη hα
