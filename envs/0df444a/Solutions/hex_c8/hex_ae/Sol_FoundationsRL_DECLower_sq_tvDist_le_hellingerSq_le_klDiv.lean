-- Prove2me | solution 1 for FoundationsRL.DECLower.sq_tvDist_le_hellingerSq_le_klDiv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:24:15.033744+00:00
-- url     : https://prove2.me/submissions/0dc181a1-1c28-4d31-8851-fcc8555a45f5

import Mathlib
import Definitions.hex_89.hex_5a.Def_FoundationsRL_DECLower_hellingerSq
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat

open MeasureTheory
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound.HELAux

/-- Hellinger integrand. -/
noncomputable def hI (a b : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt a.toReal - Real.sqrt b.toReal) ^ 2)

lemma hI_mul (a b r : ℝ≥0∞) (hr : r ≠ ⊤) : hI (a * r) (b * r) = r * hI a b := by
  unfold hI
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
  have : (Real.sqrt a.toReal * Real.sqrt r.toReal - Real.sqrt b.toReal * Real.sqrt r.toReal) ^ 2
      = r.toReal * (Real.sqrt a.toReal - Real.sqrt b.toReal) ^ 2 := by
    have h := Real.sq_sqrt (ENNReal.toReal_nonneg (a := r))
    nlinarith [h]
  rw [this, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr]

lemma measurable_hI : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ => hI p.1 p.2) := by
  unfold hI; fun_prop

/-- Independence of the dominating measure. -/
theorem hellingerSq_eq_of_dom {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ] (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    FoundationsRL.DECLower.hellingerSq μ ν =
      ∫⁻ x, hI (μ.rnDeriv ρ x) (ν.rnDeriv ρ x) ∂ρ := by
  unfold FoundationsRL.DECLower.hellingerSq
  set l := μ + ν
  have hl : l ≪ ρ := by
    intro s hs; simp only [l, Measure.add_apply, hμ hs, hν hs, add_zero]
  have hμl : μ ≪ l := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνl : ν ≪ l := by
    have : ν ≪ ν + μ := Measure.AbsolutelyContinuous.rfl.add_right μ
    simpa [l, add_comm] using this
  have h1 := Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμl
  have h2 := Measure.rnDeriv_mul_rnDeriv (κ := ρ) hνl
  change ∫⁻ x, hI (μ.rnDeriv l x) (ν.rnDeriv l x) ∂l = _
  rw [← lintegral_rnDeriv_mul hl]
  · apply lintegral_congr_ae
    filter_upwards [h1, h2, Measure.rnDeriv_lt_top l ρ] with x hx1 hx2 hx3
    simp only [Pi.mul_apply] at hx1 hx2
    rw [← hx1, ← hx2, hI_mul _ _ _ hx3.ne]
  · exact (measurable_hI.comp ((Measure.measurable_rnDeriv _ _).prodMk
      (Measure.measurable_rnDeriv _ _))).aemeasurable


/-- Bhattacharyya integrand. -/
noncomputable def bI (a b : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt a.toReal * Real.sqrt b.toReal)

lemma measurable_bI : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ => bI p.1 p.2) := by
  unfold bI; fun_prop

lemma hI_add_bI (a b : ℝ≥0∞) :
    hI a b + 2 * bI a b = ENNReal.ofReal a.toReal + ENNReal.ofReal b.toReal := by
  unfold hI bI
  have ha := Real.sq_sqrt (ENNReal.toReal_nonneg (a := a))
  have hb := Real.sq_sqrt (ENNReal.toReal_nonneg (a := b))
  have h0 : 0 ≤ Real.sqrt a.toReal * Real.sqrt b.toReal := by positivity
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  congr 1; nlinarith

lemma bI_le (a b : ℝ≥0∞) : 2 * bI a b ≤ ENNReal.ofReal a.toReal + ENNReal.ofReal b.toReal := by
  rw [← hI_add_bI]; exact le_add_self

/-- Bhattacharyya coefficient against a dominating measure. -/
noncomputable def BC {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, bI (μ.rnDeriv ρ x) (ν.rnDeriv ρ x) ∂ρ

lemma lintegral_ofReal_toReal_rnDeriv {α : Type*} [MeasurableSpace α] (μ ρ : Measure α)
    [IsFiniteMeasure μ] [SigmaFinite ρ] (hμ : μ ≪ ρ) :
    ∫⁻ x, ENNReal.ofReal (μ.rnDeriv ρ x).toReal ∂ρ = μ Set.univ := by
  rw [← Measure.lintegral_rnDeriv hμ]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top μ ρ] with x hx
  exact ENNReal.ofReal_toReal hx.ne

theorem hellingerSq_add_BC {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SigmaFinite ρ] (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    FoundationsRL.DECLower.hellingerSq μ ν + 2 * BC μ ν ρ = 2 ∧ BC μ ν ρ ≤ 1 := by
  have hm1 : Measurable fun x => hI (μ.rnDeriv ρ x) (ν.rnDeriv ρ x) := by
    have := (Measure.measurable_rnDeriv μ ρ); have := (Measure.measurable_rnDeriv ν ρ)
    unfold hI; fun_prop
  have hm2 : Measurable fun x => bI (μ.rnDeriv ρ x) (ν.rnDeriv ρ x) := by
    have := (Measure.measurable_rnDeriv μ ρ); have := (Measure.measurable_rnDeriv ν ρ)
    unfold bI; fun_prop
  have key : ∫⁻ x, (ENNReal.ofReal (μ.rnDeriv ρ x).toReal + ENNReal.ofReal (ν.rnDeriv ρ x).toReal) ∂ρ
      = 2 := by
    rw [lintegral_add_left (by fun_prop), lintegral_ofReal_toReal_rnDeriv μ ρ hμ,
      lintegral_ofReal_toReal_rnDeriv ν ρ hν]
    simp; norm_num
  constructor
  · rw [hellingerSq_eq_of_dom μ ν ρ hμ hν, BC, ← lintegral_const_mul _ hm2,
      ← lintegral_add_left hm1]
    refine Eq.trans ?_ key
    congr 1; funext x; exact hI_add_bI _ _
  · have : 2 * BC μ ν ρ ≤ 2 := by
      rw [BC, ← lintegral_const_mul _ hm2]
      refine le_trans ?_ key.le
      exact lintegral_mono fun x => bI_le _ _
    have h2 : (2 : ℝ≥0∞) * BC μ ν ρ ≤ 2 * 1 := by simpa using this
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2


lemma bI_prod {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) :
    bI (∏ i ∈ s, a i) (∏ i ∈ s, b i) = ∏ i ∈ s, bI (a i) (b i) := by
  unfold bI
  rw [ENNReal.toReal_prod, ENNReal.toReal_prod,
    Real.sqrt_prod _ (fun i _ => ENNReal.toReal_nonneg),
    Real.sqrt_prod _ (fun i _ => ENNReal.toReal_nonneg), ← Finset.prod_mul_distrib,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]

lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ρ i)] (g : ∀ i, α i → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi ρ) = ∏ i, ∫⁻ y, g i y ∂(ρ i) := by
  have hind := ProbabilityTheory.iIndepFun_pi (μ := ρ) (X := g) (fun i => (hg i).aemeasurable)
  have h := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ∀ j, α j) => g i (x i)) hind (fun i => (hg i).comp (measurable_pi_apply i))
  refine h.trans ?_
  congr 1; funext i
  exact (measurePreserving_eval ρ i).lintegral_comp (hg i)

lemma pi_eq_withDensity {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (P i)] (hP : ∀ i, P i ≪ ρ i) :
    Measure.pi P =
      (Measure.pi ρ).withDensity (fun x => ∏ i, (P i).rnDeriv (ρ i) (x i)) := by
  refine Measure.pi_eq (μ := P) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have : (Set.univ.pi s).indicator (fun x => ∏ i, (P i).rnDeriv (ρ i) (x i)) =
      fun x => ∏ i, (s i).indicator ((P i).rnDeriv (ρ i)) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [this, lintegral_pi_prod ρ _ (fun i => (Measure.measurable_rnDeriv _ _).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), Measure.setLIntegral_rnDeriv (hP i)]


theorem hellinger2_eq_one_sub_BC {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SigmaFinite ρ] (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    hellinger2 μ ν = 1 - BC μ ν ρ := by
  obtain ⟨h1, h2⟩ := hellingerSq_add_BC μ ν ρ hμ hν
  have hfin : 2 * BC μ ν ρ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top
    ENNReal.one_ne_top h2)
  have hH : FoundationsRL.DECLower.hellingerSq μ ν = 2 - 2 * BC μ ν ρ :=
    ENNReal.eq_sub_of_add_eq hfin h1
  unfold hellinger2
  rw [hH, show (2 : ℝ≥0∞) - 2 * BC μ ν ρ = 2 * (1 - BC μ ν ρ) by
    rw [ENNReal.mul_sub (fun _ _ => by norm_num), mul_one]]
  rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

lemma one_sub_mul_le (x y : ℝ≥0∞) (hx : x ≤ 1) (hy : y ≤ 1) :
    1 - x * y ≤ (1 - x) + (1 - y) := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = (1 - x) + x := (tsub_add_cancel_of_le hx).symm
    _ = (1 - x) + x * ((1 - y) + y) := by rw [tsub_add_cancel_of_le hy, mul_one]
    _ = (1 - x) + (x * (1 - y) + x * y) := by rw [mul_add]
    _ ≤ (1 - x) + ((1 - y) + x * y) := by
        gcongr
        calc x * (1 - y) ≤ 1 * (1 - y) := by gcongr
          _ = 1 - y := one_mul _
    _ = (1 - x) + (1 - y) + x * y := by rw [add_assoc]

lemma one_sub_prod_le {ι : Type*} (s : Finset ι) (b : ι → ℝ≥0∞) (hb : ∀ i, b i ≤ 1) :
    1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (1 - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (one_sub_mul_le _ _ (hb a) (Finset.prod_le_one' fun i _ => hb i)).trans
      (add_le_add le_rfl ih)

theorem hellinger_tensorization_aux {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    (P Q : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    hellinger2 (Measure.pi P) (Measure.pi Q) ≤ ∑ i, hellinger2 (P i) (Q i) := by
  set ρ : ∀ i, Measure (α i) := fun i => (2⁻¹ : ℝ≥0∞) • (P i + Q i) with hρ
  have : ∀ i, IsProbabilityMeasure (ρ i) := fun i => ⟨by
    simp only [hρ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hPρ : ∀ i, P i ≪ ρ i := fun i s hs => by
    simp only [hρ, Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero,
      ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
    exact hs.1
  have hQρ : ∀ i, Q i ≪ ρ i := fun i s hs => by
    simp only [hρ, Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero,
      ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
    exact hs.2
  have eP := pi_eq_withDensity ρ P hPρ
  have eQ := pi_eq_withDensity ρ Q hQρ
  have hP' : Measure.pi P ≪ Measure.pi ρ := by rw [eP]; exact withDensity_absolutelyContinuous _ _
  have hQ' : Measure.pi Q ≪ Measure.pi ρ := by rw [eQ]; exact withDensity_absolutelyContinuous _ _
  have mF : ∀ (R : ∀ i, Measure (α i)),
      Measurable (fun x : ∀ i, α i => ∏ i, (R i).rnDeriv (ρ i) (x i)) := fun R =>
    Finset.measurable_prod _ fun i _ => (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)
  have hBC : BC (Measure.pi P) (Measure.pi Q) (Measure.pi ρ) = ∏ i, BC (P i) (Q i) (ρ i) := by
    have dP := Measure.rnDeriv_withDensity (Measure.pi ρ) (mF P)
    have dQ := Measure.rnDeriv_withDensity (Measure.pi ρ) (mF Q)
    rw [← eP] at dP; rw [← eQ] at dQ
    unfold BC
    rw [lintegral_congr_ae (g := fun x => ∏ i, bI ((P i).rnDeriv (ρ i) (x i))
      ((Q i).rnDeriv (ρ i) (x i)))]
    · refine lintegral_pi_prod ρ (fun i y => bI ((P i).rnDeriv (ρ i) y) ((Q i).rnDeriv (ρ i) y))
        fun i => ?_
      have := Measure.measurable_rnDeriv (P i) (ρ i)
      have := Measure.measurable_rnDeriv (Q i) (ρ i)
      unfold bI; fun_prop
    · filter_upwards [dP, dQ] with x hx1 hx2
      rw [hx1, hx2]; exact bI_prod _ _ _
  rw [hellinger2_eq_one_sub_BC _ _ _ hP' hQ', hBC]
  rw [Finset.sum_congr rfl fun i _ => hellinger2_eq_one_sub_BC (P i) (Q i) (ρ i) (hPρ i) (hQρ i)]
  exact one_sub_prod_le _ _ fun i => (hellingerSq_add_BC (P i) (Q i) (ρ i) (hPρ i) (hQρ i)).2

end WeightedSpectralSketch.LowerBound.HELAux

open MeasureTheory
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound.HELTV

lemma pointwise (p q l : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 < l) :
    |p - q| ≤ l / 2 * (Real.sqrt p - Real.sqrt q) ^ 2 + 1 / l * (p + q) := by
  set a := Real.sqrt p; set b := Real.sqrt q
  have ha : a ^ 2 = p := Real.sq_sqrt hp
  have hb : b ^ 2 = q := Real.sq_sqrt hq
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have e : |p - q| = |a - b| * (a + b) := by
    rw [← ha, ← hb, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ a + b)]
  rw [e]
  set u := |a - b|
  have hu : u ^ 2 = (a - b) ^ 2 := sq_abs _
  have h1 : l * (u * (a + b)) ≤ (l ^ 2 * u ^ 2 + (a + b) ^ 2) / 2 := by
    nlinarith [sq_nonneg (l * u - (a + b))]
  have h2 : (a + b) ^ 2 ≤ 2 * (p + q) := by nlinarith [sq_nonneg (a - b)]
  have key : l * (l / 2 * (a - b) ^ 2 + 1 / l * (p + q)) = l ^ 2 / 2 * u ^ 2 + (p + q) := by
    rw [hu]; field_simp
  have h3 : l * (u * (a + b)) ≤ l * (l / 2 * (a - b) ^ 2 + 1 / l * (p + q)) := by
    rw [key]; nlinarith
  exact le_of_mul_le_mul_left h3 hl

theorem tv_sq_le {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (FoundationsRL.DECLower.tvDist μ ν ^ 2) ≤
      FoundationsRL.DECLower.hellingerSq μ ν := by
  set ρ := μ + ν with hρ
  have hμ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ ρ := by
    have : ν ≪ ν + μ := Measure.AbsolutelyContinuous.rfl.add_right μ
    simpa [hρ, add_comm] using this
  set p : α → ℝ := fun x => (μ.rnDeriv ρ x).toReal with hpdef
  set q : α → ℝ := fun x => (ν.rnDeriv ρ x).toReal with hqdef
  have hp : Integrable p ρ := Measure.integrable_toReal_rnDeriv
  have hq : Integrable q ρ := Measure.integrable_toReal_rnDeriv
  have hp0 : ∀ x, 0 ≤ p x := fun x => ENNReal.toReal_nonneg
  have hq0 : ∀ x, 0 ≤ q x := fun x => ENNReal.toReal_nonneg
  have mp : Measurable p := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mq : Measurable q := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hint : Integrable (fun x => (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) ρ := by
    refine Integrable.mono' (hp.add hq) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ha := Real.sq_sqrt (hp0 x); have hb := Real.sq_sqrt (hq0 x)
    have := mul_nonneg (Real.sqrt_nonneg (p x)) (Real.sqrt_nonneg (q x))
    simp only [Pi.add_apply]; nlinarith
  set Hr := ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂ρ
  have hH : FoundationsRL.DECLower.hellingerSq μ ν = ENNReal.ofReal Hr := by
    unfold FoundationsRL.DECLower.hellingerSq
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  have hHr0 : 0 ≤ Hr := integral_nonneg fun x => sq_nonneg _
  have hip : ∫ x, p x ∂ρ = 1 := by
    rw [Measure.integral_toReal_rnDeriv hμ]; simp
  have hiq : ∫ x, q x ∂ρ = 1 := by
    rw [Measure.integral_toReal_rnDeriv hν]; simp
  have habs : Integrable (fun x => |p x - q x|) ρ := (hp.sub hq).abs
  -- L1 bound
  have hL1 : ∀ l : ℝ, 0 < l → ∫ x, |p x - q x| ∂ρ ≤ l / 2 * Hr + 2 / l := by
    intro l hl
    calc ∫ x, |p x - q x| ∂ρ
        ≤ ∫ x, (l / 2 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 + 1 / l * (p x + q x)) ∂ρ :=
          integral_mono habs ((hint.const_mul _).add ((hp.add hq).const_mul _))
            fun x => pointwise _ _ _ (hp0 x) (hq0 x) hl
      _ = l / 2 * Hr + 2 / l := by
          rw [integral_add (f := fun x => l / 2 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2)
            (g := fun x => 1 / l * (p x + q x)) (hint.const_mul _) ((hp.add hq).const_mul _),
            integral_const_mul,
            integral_const_mul, integral_add hp hq, hip, hiq]
          ring
  -- each set
  have hset : ∀ s : Set α, MeasurableSet s → (μ.real s - ν.real s) ^ 2 ≤ Hr := by
    intro s hs
    set D := μ.real s - ν.real s
    have hD1 : ∫ x in s, (p x - q x) ∂ρ = D := by
      rw [integral_sub hp.integrableOn hq.integrableOn, Measure.setIntegral_toReal_rnDeriv hμ,
        Measure.setIntegral_toReal_rnDeriv hν]
    have hD2 : ∫ x in sᶜ, (p x - q x) ∂ρ = -D := by
      rw [integral_sub hp.integrableOn hq.integrableOn, Measure.setIntegral_toReal_rnDeriv hμ,
        Measure.setIntegral_toReal_rnDeriv hν, measureReal_compl hs, measureReal_compl hs]
      simp [D]
    have h2D : 2 * |D| ≤ ∫ x, |p x - q x| ∂ρ := by
      rw [← integral_add_compl hs habs]
      have e1 : |D| ≤ ∫ x in s, |p x - q x| ∂ρ := by
        rw [← hD1]; exact abs_integral_le_integral_abs
      have e2 : |D| ≤ ∫ x in sᶜ, |p x - q x| ∂ρ := by
        rw [← abs_neg, ← hD2]; exact abs_integral_le_integral_abs
      linarith
    by_cases hD0 : D = 0
    · rw [hD0]; simpa using hHr0
    have hpos : 0 < |D| := abs_pos.2 hD0
    have h := (h2D.trans (hL1 (2 / |D|) (by positivity)))
    rw [show 2 / |D| / 2 * Hr + 2 / (2 / |D|) = Hr / |D| + |D| by field_simp] at h
    have : |D| * |D| ≤ Hr := by
      have h' : |D| ≤ Hr / |D| := by linarith
      rwa [le_div_iff₀ hpos] at h'
    rw [← sq_abs]; nlinarith
  -- TV
  have hne : Nonempty {s : Set α // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  have hTV : FoundationsRL.DECLower.tvDist μ ν ≤ Real.sqrt Hr := by
    unfold FoundationsRL.DECLower.tvDist
    refine ciSup_le fun s => ?_
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (hset s.1 s.2)
  have hTV0 : 0 ≤ FoundationsRL.DECLower.tvDist μ ν := by
    unfold FoundationsRL.DECLower.tvDist
    refine le_trans (abs_nonneg ((μ (∅ : Set α)).toReal - (ν ∅).toReal)) ?_
    refine le_ciSup (f := fun s : {s : Set α // MeasurableSet s} =>
      |(μ s.1).toReal - (ν s.1).toReal|) ⟨Real.sqrt Hr, ?_⟩ ⟨∅, MeasurableSet.empty⟩
    rintro _ ⟨s, rfl⟩
    show |(μ s.1).toReal - (ν s.1).toReal| ≤ _
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (hset s.1 s.2)
  rw [hH]
  apply ENNReal.ofReal_le_ofReal
  calc FoundationsRL.DECLower.tvDist μ ν ^ 2 ≤ Real.sqrt Hr ^ 2 := by gcongr
    _ = Hr := Real.sq_sqrt hHr0

end WeightedSpectralSketch.LowerBound.HELTV

namespace WeightedSpectralSketch.LowerBound.HELKL

open WeightedSpectralSketch.LowerBound.HELAux

lemma pt_kl (f : ℝ) (hf : 0 ≤ f) : 2 * f - 2 * Real.sqrt f ≤ f * Real.log f := by
  rcases hf.eq_or_lt with h | h
  · subst h; simp
  set r := Real.sqrt f
  have hr : 0 < r := Real.sqrt_pos.2 h
  have hfr : f = r ^ 2 := (Real.sq_sqrt hf).symm
  have hlog : Real.log f = 2 * Real.log r := by
    rw [hfr, Real.log_pow]; push_cast; ring
  have h1 := Real.one_sub_inv_le_log_of_pos hr
  rw [hlog, hfr]
  have : r ^ 2 * (1 - r⁻¹) = r ^ 2 - r := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt (pow_pos hr 2))]

theorem hellingerSq_le_klDiv {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    FoundationsRL.DECLower.hellingerSq μ ν ≤ InformationTheory.klDiv μ ν := by
  by_cases hac : μ ≪ ν
  swap; · rw [InformationTheory.klDiv_of_not_ac hac]; exact le_top
  by_cases hint : Integrable (llr μ ν) μ
  swap; · rw [InformationTheory.klDiv_of_not_integrable hint]; exact le_top
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint]
  simp only [probReal_univ, add_sub_cancel_right]
  set f : α → ℝ := fun x => (μ.rnDeriv ν x).toReal with hfdef
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hfi : Integrable f ν := Measure.integrable_toReal_rnDeriv
  have mf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hsi : Integrable (fun x => Real.sqrt (f x)) ν := by
    refine Integrable.mono' (hfi.add (integrable_const (1 : ℝ))) (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := Real.sq_sqrt (hf0 x)
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (Real.sqrt (f x) - 1)]
  set BCr := ∫ x, Real.sqrt (f x) ∂ν
  obtain ⟨h1, h2⟩ := hellingerSq_add_BC μ ν ν hac Measure.AbsolutelyContinuous.rfl
  have hBC : BC μ ν ν = ENNReal.ofReal BCr := by
    rw [ofReal_integral_eq_lintegral_ofReal hsi
      (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _), BC]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_self ν] with x hx
    rw [bI, hx]; simp [f]
  have hBCr1 : BCr ≤ 1 := by
    have := h2; rw [hBC] at this
    exact (ENNReal.ofReal_le_one).1 this
  have hBCr0 : 0 ≤ BCr := integral_nonneg fun x => Real.sqrt_nonneg _
  have hH : FoundationsRL.DECLower.hellingerSq μ ν = ENNReal.ofReal (2 - 2 * BCr) := by
    have e : ENNReal.ofReal (2 - 2 * BCr) + 2 * BC μ ν ν = 2 := by
      rw [hBC, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by linarith) (by positivity)]
      congr 1; ring
    have hfin : 2 * BC μ ν ν ≠ ⊤ := by rw [hBC]; exact ENNReal.mul_ne_top (by norm_num) (by simp)
    exact (ENNReal.add_left_inj hfin).1 (h1.trans e.symm)
  rw [hH]
  apply ENNReal.ofReal_le_ofReal
  have hkl : ∫ x, llr μ ν x ∂μ = ∫ x, f x * Real.log (f x) ∂ν :=
    (integral_toReal_rnDeriv_mul hac).symm
  have hint' : Integrable (fun x => f x * Real.log (f x)) ν :=
    (integrable_toReal_rnDeriv_mul_iff hac).2 hint
  rw [hkl]
  have hif : ∫ x, f x ∂ν = 1 := by rw [Measure.integral_toReal_rnDeriv hac]; simp
  calc 2 - 2 * BCr = ∫ x, (2 * f x - 2 * Real.sqrt (f x)) ∂ν := by
        rw [integral_sub (hfi.const_mul 2) (hsi.const_mul 2), integral_const_mul,
          integral_const_mul, hif]; ring
    _ ≤ ∫ x, f x * Real.log (f x) ∂ν :=
        integral_mono ((hfi.const_mul 2).sub (hsi.const_mul 2)) hint' fun x => pt_kl _ (hf0 x)

end WeightedSpectralSketch.LowerBound.HELKL


open MeasureTheory InformationTheory

theorem solution {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (FoundationsRL.DECLower.tvDist μ ν ^ 2) ≤ FoundationsRL.DECLower.hellingerSq μ ν ∧
      FoundationsRL.DECLower.hellingerSq μ ν ≤ klDiv μ ν :=
  ⟨WeightedSpectralSketch.LowerBound.HELTV.tv_sq_le μ ν,
    WeightedSpectralSketch.LowerBound.HELKL.hellingerSq_le_klDiv μ ν⟩
