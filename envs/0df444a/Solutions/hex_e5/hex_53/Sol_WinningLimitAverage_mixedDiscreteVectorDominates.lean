-- Prove2me | solution 1 for WinningLimitAverage.mixedDiscreteVectorDominates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:08.66349+00:00
-- url     : https://prove2.me/submissions/d3eb3c9f-4612-4095-a7c6-3a5e42364f70

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents
import Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold

namespace WinningLimitAverage
open MeasureTheory Filter Topology

instance isProbabilityMeasure_unifIcc : IsProbabilityMeasure unifIcc := by
  constructor; simp [unifIcc]

theorem unifIcc_Ioi {t : ℝ} (h0 : 0 ≤ t) :
    unifIcc (Set.Ioi t) = ENNReal.ofReal (1 - t) := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Ioi]
  have : Set.Ioi t ∩ Set.Icc 0 1 = Set.Ioc t 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Ioc]

theorem transpose_measurePreserving (n m : ℕ) :
    MeasurePreserving (fun s : ScoreMatrix n m => fun a v => s v a) (scoreMeasure n m)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => unifIcc) := by
  have h1 : scoreMeasure n m = (Measure.pi fun _ : Fin n × Fin m => unifIcc).map
      (MeasurableEquiv.curry (Fin n) (Fin m) ℝ) := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin m) => unifIcc)
    simp only [Measure.infinitePi_eq_pi] at this
    rw [scoreMeasure, ← this]
  have h2 : (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => unifIcc) =
      (Measure.pi fun _ : Fin m × Fin n => unifIcc).map
      (MeasurableEquiv.curry (Fin m) (Fin n) ℝ) := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin n) => unifIcc)
    simp only [Measure.infinitePi_eq_pi] at this
    rw [← this]
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm (Fin n) (Fin m)))
      (Measure.pi fun _ : Fin n × Fin m => unifIcc)
      (Measure.pi fun _ : Fin m × Fin n => unifIcc) :=
    measurePreserving_piCongrLeft (fun _ => unifIcc) (Equiv.prodComm (Fin n) (Fin m))
  refine ⟨by fun_prop, ?_⟩
  rw [h1, h2, Measure.map_map (by fun_prop) (by fun_prop), ← h3.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Independence of the candidates' score columns. -/
theorem scoreMeasure_forall_columns (n m : ℕ) (E : Fin m → Set (Fin n → ℝ))
    (hE : ∀ a, MeasurableSet (E a)) :
    scoreMeasure n m {s | ∀ a, (fun v => s v a) ∈ E a} =
      ∏ a, (Measure.pi fun _ : Fin n => unifIcc) (E a) := by
  have hT := transpose_measurePreserving n m
  have : {s : ScoreMatrix n m | ∀ a, (fun v => s v a) ∈ E a} =
      (fun s : ScoreMatrix n m => fun a v => s v a) ⁻¹' (Set.univ.pi E) := by
    ext s; simp
  rw [this, hT.measure_preimage (MeasurableSet.univ_pi hE).nullMeasurableSet, Measure.pi_pi]

theorem measurableSet_of_lt_pattern {n : ℕ} (β : Fin n → ℝ) (Φ : (Fin n → Bool) → Prop) :
    MeasurableSet {x : Fin n → ℝ | Φ (fun v => decide (β v < x v))} := by
  have hf : Measurable (fun x : Fin n → ℝ => fun v => decide (β v < x v)) := by
    rw [measurable_pi_iff]
    intro v
    apply measurable_to_bool
    have h := measurableSet_lt (measurable_const (a := β v))
      (measurable_pi_apply (X := fun _ : Fin n => ℝ) v)
    convert h using 1
    ext x; simp
  exact hf (Set.to_countable _).measurableSet

theorem measurableSet_card_lt {n : ℕ} (β : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < c} := by
  have h := measurableSet_of_lt_pattern β
    (fun b => ((Finset.univ.filter fun v => b v = true).card : ℝ) < c)
  have he : {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < c} =
      {x : Fin n → ℝ | (fun b => ((Finset.univ.filter fun v => b v = true).card : ℝ) < c)
        (fun v => decide (β v < x v))} := by
    ext x; simp
  rw [he]; exact h

/-- `(∏ u)^{(n-1)/n} ≤ ∏_{v ≠ v₀} u_v` when `u_{v₀}` is the minimum of the nonnegative `u`. -/
theorem rpow_prod_le_prod_erase_min {n : ℕ} (u : Fin n → ℝ) (hu0 : ∀ v, 0 ≤ u v)
    (v0 : Fin n) (hv0 : ∀ v, u v0 ≤ u v) :
    (∏ v, u v) ^ (((n : ℝ) - 1) / n) ≤ ∏ v ∈ Finset.univ.erase v0, u v := by
  have hn : 0 < n := Fin.pos v0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ v, u v with hP
  set Q := ∏ v ∈ Finset.univ.erase v0, u v with hQ
  have hPQ : P = u v0 * Q := (Finset.mul_prod_erase _ _ (Finset.mem_univ v0)).symm
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun v _ => hu0 v
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun v _ => hu0 v
  rcases hP0.lt_or_eq with hPpos | hPzero
  · have hu0pos : 0 < u v0 := by
      rcases (hu0 v0).lt_or_eq with h | h
      · exact h
      · rw [hPQ, ← h, zero_mul] at hPpos; exact absurd hPpos (lt_irrefl 0)
    have hpow : u v0 ^ n ≤ P := by
      have : ∏ _v : Fin n, u v0 ≤ P :=
        Finset.prod_le_prod (fun v _ => hu0 v0) (fun v _ => hv0 v)
      simpa [Finset.prod_const] using this
    have hroot : u v0 ≤ P ^ ((1 : ℝ) / n) := by
      have h1 : u v0 = (u v0 ^ n) ^ ((1 : ℝ) / n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0pos.le]
        field_simp
        simp
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hpow (by positivity)
    have hexp : ((n : ℝ) - 1) / n = 1 - 1 / n := by field_simp
    rw [hexp, Real.rpow_sub hPpos, Real.rpow_one]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hPpos _)]
    calc P = u v0 * Q := hPQ
      _ = Q * u v0 := mul_comm _ _
      _ ≤ Q * P ^ ((1 : ℝ) / n) := mul_le_mul_of_nonneg_left hroot hQ0
  · rw [← hPzero]
    rcases Nat.lt_or_ge 1 n with h2 | h1
    · rw [Real.zero_rpow]
      · exact hQ0
      · have : (1 : ℝ) < n := by exact_mod_cast h2
        exact (div_pos (by linarith) hnR).ne'
    · have : n = 1 := by omega
      subst this
      have : Finset.univ.erase v0 = (∅ : Finset (Fin 1)) := by
        ext v; simp [Fin.fin_one_eq_zero v, Fin.fin_one_eq_zero v0]
      simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero]
      rw [hQ, this, Finset.prod_empty]

/-- `0 ≤ 2 ln m / m ≤ 1`. -/
theorem dsBase_nonneg (m : ℕ) : 0 ≤ dsBase m := by
  unfold dsBase
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    have := Real.log_nonneg this
    positivity

theorem two_log_le (m : ℕ) : 2 * Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  have hm : (0 : ℝ) < m := by exact_mod_cast h
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hm.le] at h1
  have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  nlinarith [sq_nonneg (Real.sqrt m - 2)]

theorem dsBase_le_one (m : ℕ) : dsBase m ≤ 1 := by
  unfold dsBase
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have hm : (0 : ℝ) < m := by exact_mod_cast h
    rw [div_le_one hm]; exact two_log_le m

theorem one_sub_dsBase_pow_le (m : ℕ) (hm : 0 < m) :
    (1 - dsBase m) ^ m ≤ 1 / (m : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have := Real.one_sub_div_pow_le_exp_neg (n := m) (t := 2 * Real.log m) (two_log_le m)
  unfold dsBase
  refine this.trans (le_of_eq ?_)
  rw [Real.exp_neg, show 2 * Real.log m = Real.log ((m : ℝ) ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]

theorem dsLevel_mem (n m p : ℕ) : 0 ≤ dsLevel n m p ∧ dsLevel n m p ≤ 1 := by
  unfold dsLevel
  have h0 := dsBase_nonneg m
  have h1 := dsBase_le_one m
  have he : 0 ≤ ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2) := by positivity
  constructor
  · have := Real.rpow_le_one h0 h1 he; linarith
  · have := Real.rpow_nonneg h0 (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2))
    linarith

theorem unifIcc_Ici {t : ℝ} (h0 : 0 ≤ t) :
    unifIcc (Set.Ici t) = ENNReal.ofReal (1 - t) := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici t ∩ Set.Icc 0 1 = Set.Icc t 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Icc]

instance isProbabilityMeasure_scoreMeasure (n m : ℕ) : IsProbabilityMeasure (scoreMeasure n m) := by
  unfold scoreMeasure; infer_instance

theorem scoreProb_le_one (n m : ℕ) (A : Set (ScoreMatrix n m)) : scoreProb n m A ≤ 1 := by
  unfold scoreProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem scoreProb_nonneg (n m : ℕ) (A : Set (ScoreMatrix n m)) : 0 ≤ scoreProb n m A :=
  ENNReal.toReal_nonneg

/-- `Pr[A] ≥ 1 − Pr[Aᶜ]` for an arbitrary (not necessarily measurable) set. -/
theorem one_sub_compl_le_scoreProb (n m : ℕ) (A : Set (ScoreMatrix n m)) :
    1 - (scoreMeasure n m Aᶜ).toReal ≤ scoreProb n m A := by
  set μ := scoreMeasure n m
  have hsum : (1 : ENNReal) ≤ μ A + μ Aᶜ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
  have h1 : 1 ≤ (μ A).toReal + (μ Aᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsum
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  unfold scoreProb; linarith

/-- Squeeze: if `Pr[Aᶜ] ≤ b m` eventually and `b m → 0`, then `Pr[A] → 1`. -/
theorem tendsto_scoreProb_one_of_compl_le {n : ℕ} (A : ∀ m, Set (ScoreMatrix n m)) (b : ℕ → ℝ)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (hle : ∀ᶠ m in Filter.atTop, (scoreMeasure n m (A m)ᶜ).toReal ≤ b m) :
    Filter.Tendsto (fun m => scoreProb n m (A m)) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun m => 1 - b m) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hle] with m hm
    linarith [one_sub_compl_le_scoreProb n m (A m)]
  · filter_upwards with m using scoreProb_le_one n m (A m)

theorem integrableOn_one_sub_rpow {θ : ℝ} (hθ1 : θ < 1) :
    IntegrableOn (fun y : ℝ => (1 - y) ^ (-θ)) (Set.Icc 0 1) := by
  have h : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-θ)) volume 0 1 := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -θ) (by linarith)
    have := h0.comp_sub_left 1
    simpa using this.symm
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h
  exact h

theorem integral_one_sub_rpow {θ : ℝ} (hθ1 : θ < 1) :
    ∫ y, (1 - y) ^ (-θ) ∂unifIcc = 1 / (1 - θ) := by
  rw [unifIcc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun y => y ^ (-θ)) 1]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith))]
  have : -θ + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow this, show -θ + 1 = 1 - θ by ring]
  simp

/-- Tail bound for a product of independent uniforms: `Pr[∏ (1 - x_v) ≤ t] ≤ t^θ (1-θ)^{-n}`. -/
theorem prod_uniform_tail_le (n : ℕ) {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => unifIcc).real {x | ∏ v, (1 - x v) ≤ t} ≤
      t ^ θ * (1 / (1 - θ)) ^ n := by
  set ν := Measure.pi fun _ : Fin n => unifIcc
  set F : (Fin n → ℝ) → ℝ := fun x => ∏ v, (1 - x v) ^ (-θ)
  have hint : Integrable F ν := by
    apply Integrable.fintype_prod (f := fun _ y => (1 - y) ^ (-θ))
    intro i
    exact integrableOn_one_sub_rpow hθ1
  have hIF : ∫ x, F x ∂ν = (1 / (1 - θ)) ^ n := by
    simp only [F, ν]
    rw [integral_fintype_prod_eq_pow (fun y : ℝ => (1 - y) ^ (-θ)), integral_one_sub_rpow hθ1,
      Fintype.card_fin]
  have hae : ∀ᵐ x ∂ν, ∀ v, x v ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro v
    have hmp := measurePreserving_eval (μ := fun _ : Fin n => unifIcc) v
    have h1 : ∀ᵐ y ∂unifIcc, y ∈ Set.Ico (0 : ℝ) 1 := by
      have hIcc : ∀ᵐ y ∂unifIcc, y ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      have hne : ∀ᵐ y ∂unifIcc, y ≠ 1 := by
        rw [ae_iff]
        simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
        rw [unifIcc, Measure.restrict_apply (measurableSet_singleton 1)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      filter_upwards [hIcc, hne] with y hy hy1
      exact ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
    exact hmp.quasiMeasurePreserving.ae h1
  have hF0 : 0 ≤ᵐ[ν] F := by
    filter_upwards [hae] with x hx
    exact Finset.prod_nonneg fun v _ => Real.rpow_nonneg (by linarith [(hx v).2]) _
  have hmk := mul_meas_ge_le_integral_of_nonneg hF0 hint (t ^ (-θ))
  rw [hIF] at hmk
  have hsub : {x | ∏ v, (1 - x v) ≤ t} ≤ᵐ[ν] {x | t ^ (-θ) ≤ F x} := by
    filter_upwards [hae] with x hx
    show ∏ v, (1 - x v) ≤ t → t ^ (-θ) ≤ F x
    intro hxt
    have hpos : 0 < ∏ v, (1 - x v) := Finset.prod_pos fun v _ => by linarith [(hx v).2]
    have := Real.rpow_le_rpow_of_nonpos hpos hxt (by linarith : -θ ≤ 0)
    simp only [F]
    rw [← Real.finset_prod_rpow _ _ (fun v _ => by linarith [(hx v).2])] at this
    exact this
  have hmono : ν.real {x | ∏ v, (1 - x v) ≤ t} ≤ ν.real {x | t ^ (-θ) ≤ F x} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have htθ : 0 < t ^ (-θ) := Real.rpow_pos_of_pos ht _
  have : ν.real {x | t ^ (-θ) ≤ F x} ≤ t ^ θ * (1 / (1 - θ)) ^ n := by
    have h2 : t ^ (-θ) = (t ^ θ)⁻¹ := Real.rpow_neg ht.le θ
    rw [h2] at hmk ⊢
    exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht θ)).1 hmk
  linarith

/-- `m · (c ln m / m)^{1+δ} → 0`. -/
theorem tendsto_mul_log_div_rpow (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => (m : ℝ) * (c * Real.log m / m) ^ (1 + δ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ (1 + δ) / x ^ δ) atTop (𝓝 0) :=
    (_root_.isLittleO_log_rpow_rpow_atTop (1 + δ) hδ).tendsto_div_nhds_zero
  have h2 : Tendsto (fun m : ℕ => c ^ (1 + δ) * (Real.log m ^ (1 + δ) / (m : ℝ) ^ δ)) atTop
      (𝓝 (c ^ (1 + δ) * 0)) :=
    (h1.comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm'
  rw [Real.div_rpow (by positivity) hm0.le, Real.mul_rpow hc hlog, Real.rpow_add hm0,
    Real.rpow_one]
  field_simp

theorem scoreMeasure_column (n m : ℕ) (a : Fin m) (E : Set (Fin n → ℝ)) (hE : MeasurableSet E) :
    scoreMeasure n m {s | (fun v => s v a) ∈ E} = (Measure.pi fun _ : Fin n => unifIcc) E := by
  have h := scoreMeasure_forall_columns n m (fun b => if b = a then E else Set.univ)
    (fun b => by split_ifs <;> simp [hE])
  have hs : {s : ScoreMatrix n m | (fun v => s v a) ∈ E} =
      {s | ∀ b, (fun v => s v b) ∈ (if b = a then E else Set.univ)} := by
    ext s; simp only [Set.mem_setOf_eq]; constructor
    · intro h b; split_ifs with hb
      · subst hb; exact h
      · trivial
    · intro h; simpa using h a
  rw [hs, h]
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem ae_scoreMeasure_mem_Icc (n m : ℕ) :
    ∀ᵐ s ∂(scoreMeasure n m), ∀ v a, s v a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro v
  have hv := measurePreserving_eval (μ := fun _ : Fin n => Measure.pi fun _ : Fin m => unifIcc) v
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unifIcc), ∀ a, x a ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro a
    have ha := measurePreserving_eval (μ := fun _ : Fin m => unifIcc) a
    exact ha.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
  exact hv.quasiMeasurePreserving.ae h2


theorem dsBase_pos {m : ℕ} (hm : 2 ≤ m) : 0 < dsBase m := by
  unfold dsBase
  have : (1 : ℝ) < m := by exact_mod_cast hm
  have := Real.log_pos this
  positivity

theorem dsBase_lt_one {m : ℕ} (hm : 2 ≤ m) : dsBase m < 1 := by
  unfold dsBase
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [div_lt_one hm0]
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hs1 : Real.sqrt m ≠ 1 := by
    intro h
    have := Real.sq_sqrt hm0.le
    rw [h] at this; linarith
  have h1 : Real.log (Real.sqrt m) < Real.sqrt m - 1 := Real.log_lt_sub_one_of_pos hs hs1
  rw [Real.log_sqrt hm0.le] at h1
  have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  nlinarith [sq_nonneg (Real.sqrt m - 2)]


theorem measurableSet_preimage_bool {X ι : Type*} [MeasurableSpace X] [Finite ι]
    (f : X → ι → Bool) (hf : ∀ i, MeasurableSet {x | f x i = true}) (S : Set (ι → Bool)) :
    MeasurableSet (f ⁻¹' S) := by
  have : Measurable f := by
    rw [measurable_pi_iff]; intro i
    exact measurable_to_bool (hf i)
  exact this (Set.to_countable _).measurableSet

theorem DS_countable (n m : ℕ) : (DS n m).Countable := by
  have : DS n m ⊆ Set.range (fun p : Fin n → Fin (n ^ 2 + 1) => fun v => dsLevel n m (p v)) := by
    intro β hβ
    choose p hp1 hp2 hpv using hβ
    exact ⟨fun v => ⟨p v, by have := hp2 v; omega⟩, funext fun v => (hpv v).symm⟩
  exact (Set.countable_range _).mono this

theorem measurableSet_eventAD (n m : ℕ) : MeasurableSet (eventAD n m) := by
  have : eventAD n m = ⋂ a : Fin m, ⋃ β ∈ {β ∈ DS n m |
      dsBase m ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) < scoreSummary n β},
      {s : ScoreMatrix n m | (Finset.univ.filter fun v => s v a < β v).card = n} := by
    ext s; simp [eventAD, and_assoc]
  rw [this]
  refine MeasurableSet.iInter fun a => MeasurableSet.biUnion
    ((DS_countable n m).mono (fun β hβ => hβ.1)) fun β _ => ?_
  have := measurableSet_preimage_bool (fun (s : ScoreMatrix n m) (v : Fin n) => decide (s v a < β v))
    (fun v => by
      simpa using measurableSet_lt ((measurable_pi_apply (X := fun _ : Fin m => ℝ) a).comp
          (measurable_pi_apply (X := fun _ : Fin n => Fin m → ℝ) v))
        measurable_const)
    {c | (Finset.univ.filter fun v => c v = true).card = n}
  simpa using this

theorem measurableSet_eventAR (n m : ℕ) : MeasurableSet (eventAR n m) := by
  have : eventAR n m = ⋂ β ∈ DS n m, ({_s : ScoreMatrix n m | ¬ dsBase m < scoreSummary n β} ∪
      ⋃ a : Fin m, {s : ScoreMatrix n m |
        (n : ℝ) - 1 ≤ ((Finset.univ.filter fun v => β v < s v a).card : ℝ)}) := by
    ext s; simp [eventAR, or_iff_not_imp_left]
  rw [this]
  refine MeasurableSet.biInter (DS_countable n m) fun β _ => ?_
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun a => ?_)
  · by_cases h : dsBase m < scoreSummary n β <;> simp [h]
  · have := measurableSet_preimage_bool
      (fun (s : ScoreMatrix n m) (v : Fin n) => decide (β v < s v a))
      (fun v => by
        simpa using measurableSet_lt measurable_const
          ((measurable_pi_apply (X := fun _ : Fin m => ℝ) a).comp
          (measurable_pi_apply (X := fun _ : Fin n => Fin m → ℝ) v)))
      {c | (n : ℝ) - 1 ≤ ((Finset.univ.filter fun v => c v = true).card : ℝ)}
    simpa using this

end WinningLimitAverage

namespace WinningLimitAverage
open Finset

/-- quadratic-form bound: `yᵀ M y ≥ (k+1)/(2k) · c₀` on the simplex -/
theorem quad_bound (k : ℕ) (hk : 0 < k) (M : Fin k → Fin k → ℝ) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hdiag : ∀ i, c0 ≤ M i i) (hoff : ∀ i j, i ≠ j → c0 ≤ M i j + M j i)
    (y : Fin k → ℝ) (hy : ∀ j, 0 ≤ y j) (hy1 : ∑ j, y j = 1) :
    ((k : ℝ) + 1) / (2 * k) * c0 ≤ ∑ i, y i * ∑ j, M i j * y j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : 2 * ∑ i, y i * ∑ j, M i j * y j = ∑ i, ∑ j, y i * y j * (M i j + M j i) := by
    have e1 : ∑ i, y i * ∑ j, M i j * y j = ∑ i, ∑ j, y i * y j * M i j := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have e2 : ∑ i, ∑ j, y i * y j * M i j = ∑ i, ∑ j, y i * y j * M j i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [e1]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← e2]; ring
  have hlow : ∑ i, ∑ j, y i * y j * (c0 + if i = j then c0 else 0) ≤
      ∑ i, ∑ j, y i * y j * (M i j + M j i) := by
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hy i) (hy j))
    split_ifs with h
    · subst h; linarith [hdiag i]
    · linarith [hoff i j h]
  have hcomp : ∑ i, ∑ j, y i * y j * (c0 + if i = j then c0 else 0) =
      c0 * (∑ i, y i) * (∑ j, y j) + c0 * ∑ i, y i ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj; simp [Ne.symm hj]
      · simp
  have hcs : (∑ i, y i) ^ 2 ≤ (k : ℝ) * ∑ i, y i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := y)
    simpa using this
  rw [hy1] at hcomp hcs
  have hsq : 1 / (k : ℝ) ≤ ∑ i, y i ^ 2 := by
    rw [div_le_iff₀ hkR]; linarith
  have key : ((k : ℝ) + 1) / (2 * k) * c0 = c0 / 2 + c0 * (1 / k) / 2 := by
    field_simp
  have : c0 * (1 / k) ≤ c0 * ∑ i, y i ^ 2 := mul_le_mul_of_nonneg_left hsq hc0
  nlinarith

/-- minimax step of Lemma 4.6 -/
theorem exists_mixed (k : ℕ) (hk : 0 < k) (M : Fin k → Fin k → ℝ) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hdiag : ∀ i, c0 ≤ M i i) (hoff : ∀ i j, i ≠ j → c0 ≤ M i j + M j i) :
    ∃ x : Fin k → ℝ, (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧
      ∀ i, ((k : ℝ) + 1) / (2 * k) * c0 ≤ ∑ j, M i j * x j := by
  set c := ((k : ℝ) + 1) / (2 * k) * c0
  set L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin M
  have hL : ∀ x i, L x i = ∑ j, M i j * x j := by
    intro x i; rfl
  by_contra hne
  push_neg at hne
  set K := L '' stdSimplex ℝ (Fin k)
  set C := Set.Ici (fun _ : Fin k => c)
  have hK1 : Convex ℝ K := (convex_stdSimplex ℝ (Fin k)).linear_image L
  have hK2 : IsCompact K := (isCompact_stdSimplex ℝ (Fin k)).image L.continuous_of_finiteDimensional
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxC
    obtain ⟨i, hi⟩ := hne x hx.1 hx.2
    have := hxC i
    rw [hL] at this; linarith
  obtain ⟨f, u, v, hfK, huv, hfC⟩ :=
    geometric_hahn_banach_compact_closed hK1 hK2 (convex_Ici _) isClosed_Ici hdisj
  set w : Fin k → ℝ := fun i => f (fun j => if i = j then 1 else 0)
  have hf : ∀ z, f z = ∑ i, z i * w i := by
    intro z
    conv_lhs => rw [pi_eq_sum_univ z]
    simp [map_sum, map_smul, w]
  have hcC : (fun _ : Fin k => c) ∈ C := Set.mem_Ici.2 le_rfl
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    by_contra hwi
    push_neg at hwi
    set S := ∑ j, w j
    set t := |c * S - v| / (-w i) + 1
    have hwi' : 0 < -w i := by linarith
    have ht : 0 ≤ t := by positivity
    have hb : (fun j => c + t * (if i = j then 1 else 0)) ∈ C := by
      rw [Set.mem_Ici]; intro j; simp only; split_ifs <;> simp [ht]
    have h1 := hfC _ hb
    rw [hf] at h1
    have : ∑ j, (c + t * (if i = j then 1 else 0)) * w j = c * S + t * w i := by
      simp only [add_mul, Finset.sum_add_distrib, S, Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [this] at h1
    have h2 : t * (-w i) = |c * S - v| + (-w i) := by
      simp only [t]; rw [add_mul, div_mul_cancel₀ _ hwi'.ne', one_mul]
    have h3 : c * S - v ≤ |c * S - v| := le_abs_self _
    nlinarith
  set S := ∑ j, w j
  have hS : 0 < S := by
    rcases (Finset.sum_nonneg fun j _ => hw j).lt_or_eq with h | h
    · exact h
    · exfalso
      have hw0 : ∀ j, w j = 0 := by
        intro j
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw j).1 h.symm j (Finset.mem_univ _)
        exact this
      have hf0 : ∀ z, f z = 0 := by intro z; rw [hf]; simp [hw0]
      have hu := hfC _ hcC
      have hx : L (fun _ => 1 / (k : ℝ)) ∈ K := by
        refine ⟨_, ⟨fun j => by positivity, ?_⟩, rfl⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : (0 : ℝ) < k := by exact_mod_cast hk
        field_simp
      have := hfK _ hx
      rw [hf0] at this hu
      linarith
  set y : Fin k → ℝ := fun j => w j / S
  have hy : ∀ j, 0 ≤ y j := fun j => div_nonneg (hw j) hS.le
  have hy1 : ∑ j, y j = 1 := by
    simp only [y, ← Finset.sum_div]; exact div_self hS.ne'
  have hyK : L y ∈ K := ⟨y, ⟨hy, hy1⟩, rfl⟩
  have h1 := hfK _ hyK
  have h2 := hfC _ hcC
  rw [hf] at h1 h2
  have e2 : ∑ i, (fun _ : Fin k => c) i * w i = c * S := by simp [Finset.mul_sum, S]
  have e1 : ∑ i, L y i * w i = S * ∑ i, y i * ∑ j, M i j * y j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [hL]; simp only [y]; field_simp
  rw [e1] at h1; rw [e2] at h2
  have hq := quad_bound k hk M c0 hc0 hdiag hoff y hy hy1
  have : S * c ≤ S * ∑ i, y i * ∑ j, M i j * y j := mul_le_mul_of_nonneg_left hq hS.le
  linarith

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory ProbabilityTheory

/-- the law of one mixed coordinate: `j` with probability `x j` -/
noncomputable def mixLaw {k : ℕ} (x : Fin k → ℝ) : Measure (Fin k) :=
  ∑ j, ENNReal.ofReal (x j) • Measure.dirac j

theorem mixLaw_isProb {k : ℕ} (x : Fin k → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∑ j, x j = 1) :
    IsProbabilityMeasure (mixLaw x) := by
  constructor
  simp only [mixLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hx0 j), hx1, ENNReal.ofReal_one]

theorem integral_mixLaw {k : ℕ} (x : Fin k → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∑ j, x j = 1)
    (g : Fin k → ℝ) :
    ∫ j, g j ∂(mixLaw x) = ∑ j, x j * g j := by
  have := mixLaw_isProb x hx0 hx1
  rw [integral_fintype (Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro j _
  have : (mixLaw x).real {j} = x j := by
    simp only [measureReal_def, mixLaw, Measure.coe_finset_sum, Finset.sum_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton j)]
    rw [Finset.sum_eq_single j]
    · simp [Measure.dirac_apply, ENNReal.toReal_ofReal (hx0 j)]
    · intro i _ hij
      simp only [Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff, hij, if_false]; simp
    · simp
  rw [this, smul_eq_mul]


theorem exists_good_choice (n k : ℕ) (hn : 0 < n) (x : Fin k → ℝ) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∑ j, x j = 1) (f : Fin k → Fin n → Fin k → ℝ) (hf : ∀ i v j, f i v j ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : Fin n → Fin k → ℝ) (hℓ : ∀ v j, 0 ≤ ℓ v j) (Λ a t : ℝ) (hΛ : 0 < Λ) (ht : 0 ≤ t)
    (hmean : ∑ v, ∑ j, x j * ℓ v j ≤ a * Λ)
    (hsum : k * Real.exp (-2 * t ^ 2 / n) + a < 1) :
    ∃ σ : Fin n → Fin k, (∀ i, (∑ v, ∑ j, x j * f i v j) - t < ∑ v, f i v (σ v)) ∧
      ∑ v, ℓ v (σ v) < Λ := by
  have := mixLaw_isProb x hx0 hx1
  set μ := Measure.pi fun _ : Fin n => mixLaw x
  have hint : ∀ v (g : Fin k → ℝ), ∫ σ, g (σ v) ∂μ = ∑ j, x j * g j := by
    intro v g
    rw [← integral_mixLaw x hx0 hx1 g]
    have hmp : MeasurePreserving (Function.eval v) μ (mixLaw x) :=
      measurePreserving_eval (μ := fun _ : Fin n => mixLaw x) v
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (measurable_pi_apply v).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
  set E : Fin k → Fin n → ℝ := fun i v => ∑ j, x j * f i v j
  set X : Fin k → Fin n → (Fin n → Fin k) → ℝ := fun i v σ => E i v - f i v (σ v)
  have hFail : ∀ i, μ.real {σ | t ≤ ∑ v, X i v σ} ≤ Real.exp (-2 * t ^ 2 / n) := by
    intro i
    have hind : iIndepFun (fun v σ => X i v σ) μ :=
      iIndepFun_pi (X := fun v (j : Fin k) => E i v - f i v j)
        (fun v => (Measurable.of_discrete).aemeasurable)
    have hsub : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (fun σ => X i v σ) ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2) μ := by
      intro v _
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun σ => -f i v (σ v))
        (a := -1) (b := 0) (Measurable.of_discrete).aemeasurable
        (Filter.Eventually.of_forall fun σ => by
          have := hf i v (σ v); constructor <;> linarith [this.1, this.2])
      have hm : μ[fun σ => -f i v (σ v)] = -E i v := by
        rw [integral_neg, hint v (f i v)]
      have e : (fun σ => -f i v (σ v) - μ[fun σ => -f i v (σ v)]) = fun σ => X i v σ := by
        funext σ; rw [hm]; simp only [X]; ring
      rw [e] at h; exact h
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub ht
    refine h.trans (le_of_eq ?_)
    congr 1
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    field_simp
    ring
  set G : (Fin n → Fin k) → ℝ := fun σ => ∑ v, ℓ v (σ v)
  have hMF : μ.real {σ | Λ ≤ G σ} ≤ a := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := G)
      (Filter.Eventually.of_forall fun σ => Finset.sum_nonneg fun v _ => hℓ v (σ v))
      Integrable.of_finite Λ
    have hG : ∫ σ, G σ ∂μ = ∑ v, ∑ j, x j * ℓ v j := by
      simp only [G]
      rw [integral_finset_sum _ (fun v _ => Integrable.of_finite)]
      exact Finset.sum_congr rfl fun v _ => hint v (ℓ v)
    rw [hG] at h
    have := h.trans hmean
    nlinarith [measureReal_nonneg (μ := μ) (s := {σ | Λ ≤ G σ})]
  set bad := (⋃ i, {σ : Fin n → Fin k | t ≤ ∑ v, X i v σ}) ∪ {σ | Λ ≤ G σ}
  have hbad : μ.real bad < 1 := by
    calc μ.real bad ≤ μ.real (⋃ i, {σ : Fin n → Fin k | t ≤ ∑ v, X i v σ}) +
          μ.real {σ | Λ ≤ G σ} := measureReal_union_le _ _
      _ ≤ (∑ i : Fin k, μ.real {σ : Fin n → Fin k | t ≤ ∑ v, X i v σ}) + a :=
          add_le_add (measureReal_iUnion_fintype_le _) hMF
      _ ≤ (∑ _i : Fin k, Real.exp (-2 * t ^ 2 / n)) + a :=
          add_le_add (Finset.sum_le_sum fun i _ => hFail i) le_rfl
      _ < 1 := by simpa using hsum
  have : ∃ σ, σ ∉ bad := by
    by_contra h
    push_neg at h
    have : bad = Set.univ := Set.eq_univ_of_forall h
    rw [this, probReal_univ] at hbad
    exact lt_irrefl _ hbad
  obtain ⟨σ, hσ⟩ := this
  simp only [bad, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
    not_le] at hσ
  refine ⟨σ, fun i => ?_, hσ.2⟩
  have := hσ.1 i
  simp only [X, Finset.sum_sub_distrib] at this
  linarith
end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory

/-- On `DS` with `m ≥ 2`, every coordinate gap `1 - β_v` is in `(0, 1]`. -/
theorem DS_gap_pos {n m : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {β : Fin n → ℝ} (hβ : β ∈ DS n m) (v : Fin n) :
    0 < 1 - β v ∧ 1 - β v ≤ 1 := by
  obtain ⟨p, hp1, -, hpv⟩ := hβ v
  have hb0 := dsBase_pos hm
  have hpos : 0 < 1 - dsLevel n m p := by
    unfold dsLevel; simp only [sub_sub_cancel]; exact Real.rpow_pos_of_pos hb0 _
  rw [hpv]; exact ⟨hpos, by linarith [(dsLevel_mem n m p).1]⟩

theorem scoreSummary_eq_exp {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ v, 0 < 1 - β v) :
    scoreSummary n β = Real.exp (-(∑ v, ((n : ℝ) - 1) / n * (-Real.log (1 - β v)))) := by
  unfold scoreSummary
  rw [Real.rpow_def_of_pos (Finset.prod_pos fun v _ => hβ v),
    Real.log_prod (fun v _ => (hβ v).ne')]
  congr 1
  rw [Finset.sum_mul]; simp only [← Finset.mul_sum]; rw [Finset.mul_sum]
  simp only [neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro v _; ring

theorem DS_zero_base {n m : ℕ} (hm : m ≤ 1) (hn : 0 < n) {β : Fin n → ℝ} (hβ : β ∈ DS n m) :
    scoreSummary n β = (0 : ℝ) ^ (((n : ℝ) - 1) / n) := by
  have hb : dsBase m = 0 := by
    unfold dsBase
    interval_cases m <;> simp
  unfold scoreSummary
  congr 1
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩)
  obtain ⟨p, hp1, -, hpv⟩ := hβ ⟨0, hn⟩
  rw [hpv]; unfold dsLevel; rw [hb, Real.zero_rpow]
  · ring
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    positivity

theorem mixedDiscreteVectorDominates_aux (n m k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hnk : (k : ℝ) < Real.exp (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) / (n : ℝ) ^ 4)
    (β : Fin k → Fin n → ℝ) (hβ : ∀ i, β i ∈ DS n m)
    (hB : ∀ i, dsBase m ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) < scoreSummary n (β i)) :
    ∃ β₀ ∈ DS n m, dsBase m < scoreSummary n β₀ ∧
      ∀ i, (((k : ℝ) + 1) / (2 * k) - (n : ℝ) ^ (-(1 : ℝ) / 3)) * n ≤
        ((Finset.univ.filter fun v => β i v ≤ β₀ v).card : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- Step 0: `m ≥ 2`
  have hm : 2 ≤ m := by
    by_contra hm
    push_neg at hm
    have h0 := hB ⟨0, hk⟩
    rw [DS_zero_base (by omega) hn (hβ _)] at h0
    have hb : dsBase m = 0 := by unfold dsBase; interval_cases m <;> simp
    rw [hb] at h0
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have : n = 1 := by omega
      subst this; norm_num at h0
    · have h2R : (2 : ℝ) ≤ n := by exact_mod_cast h2
      rw [Real.zero_rpow, Real.zero_rpow] at h0
      · exact lt_irrefl _ h0
      · have : (0 : ℝ) < ((n : ℝ) - 1) / n := div_pos (by linarith) hnR
        exact this.ne'
      · have : (1 : ℝ) < (n : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num) h2R 4; norm_num at this; linarith
        have : (0 : ℝ) < ((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4 := div_pos (by linarith) (by positivity)
        exact this.ne'
  set base := dsBase m
  have hb0 : 0 < base := dsBase_pos hm
  have hb1 : base < 1 := dsBase_lt_one hm
  set Λ := -Real.log base
  have hΛ : 0 < Λ := by simp only [Λ]; have := Real.log_neg hb0 hb1; linarith
  have hbase : ∀ q : ℝ, base ^ q = Real.exp (-(Λ * q)) := by
    intro q; rw [Real.rpow_def_of_pos hb0]; simp only [Λ]; ring_nf
  set a := ((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4
  -- weights
  set ℓ : Fin n → Fin k → ℝ := fun v j => ((n : ℝ) - 1) / n * (-Real.log (1 - β j v))
  have hgap := fun j v => DS_gap_pos hm hn (hβ j) v
  have hℓ : ∀ v j, 0 ≤ ℓ v j := by
    intro v j
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_nonpos (hgap j v).1.le (hgap j v).2
    have : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg (by linarith) hnR.le
    simp only [ℓ]; nlinarith
  have hSum : ∀ j, ∑ v, ℓ v j < Λ * a := by
    intro j
    have h := hB j
    rw [scoreSummary_eq_exp (fun v => (hgap j v).1), hbase] at h
    have := Real.exp_lt_exp.1 h
    simp only [ℓ]; linarith
  -- minimax
  set f : Fin k → Fin n → Fin k → ℝ := fun i v j => if β i v ≤ β j v then 1 else 0
  set M : Fin k → Fin k → ℝ := fun i j => ∑ v, f i v j
  obtain ⟨x, hx0, hx1, hxM⟩ := exists_mixed k hk M n hnR.le
    (fun i => by simp [M, f])
    (fun i j _ => by
      simp only [M, ← Finset.sum_add_distrib]
      have : ∀ v ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) ≤ f i v j + f j v i := by
        intro v _; simp only [f]
        rcases le_total (β i v) (β j v) with h | h
        · simp only [h, if_true]; split_ifs <;> norm_num
        · simp only [h, if_true]; split_ifs <;> norm_num
      have := Finset.sum_le_sum this
      simpa using this)
  have hE : ∀ i, ((k : ℝ) + 1) / (2 * k) * n ≤ ∑ v, ∑ j, x j * f i v j := by
    intro i
    have := hxM i
    have e : ∑ v, ∑ j, x j * f i v j = ∑ j, M i j * x j := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      simp only [M, Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _; ring
    rw [e]; exact this
  -- parameters
  set t := (n : ℝ) ^ ((2 : ℝ) / 3)
  have ht : 0 ≤ t := by positivity
  have ht2 : -2 * t ^ 2 / n = -(2 * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    simp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    have : (n : ℝ) ^ ((2 : ℝ) / 3 * ((2 : ℕ) : ℝ)) = (n : ℝ) ^ ((1 : ℝ) / 3) * n := by
      rw [← Real.rpow_add_one hnR.ne']; norm_num
    rw [this]; field_simp
  have hsum : k * Real.exp (-2 * t ^ 2 / n) + a < 1 := by
    rw [ht2]
    have h1 : (k : ℝ) * Real.exp (-(2 * (n : ℝ) ^ ((1 : ℝ) / 3))) < 1 / (n : ℝ) ^ 4 := by
      rw [lt_div_iff₀ (by positivity)] at hnk
      rw [lt_div_iff₀ (by positivity), Real.exp_neg]
      have he := Real.exp_pos (2 * (n : ℝ) ^ ((1 : ℝ) / 3))
      field_simp
      linarith
    have h2 : a = 1 - 1 / (n : ℝ) ^ 4 := by simp only [a]; field_simp
    rw [h2]; linarith
  have hmean : ∑ v, ∑ j, x j * ℓ v j ≤ a * Λ := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ v, x j * ℓ v j = ∑ j, x j * ∑ v, ℓ v j := by
          apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
      _ ≤ ∑ j, x j * (Λ * a) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hSum j).le (hx0 j)
      _ = a * Λ := by rw [← Finset.sum_mul, hx1]; ring
  obtain ⟨σ, hσ1, hσ2⟩ := exists_good_choice n k hn x hx0 hx1 f
    (fun i v j => by simp only [f]; split_ifs <;> norm_num) ℓ hℓ Λ a t hΛ ht hmean hsum
  refine ⟨fun v => β (σ v) v, fun v => hβ (σ v) v, ?_, fun i => ?_⟩
  · rw [scoreSummary_eq_exp (fun v => (hgap (σ v) v).1)]
    have : base = Real.exp (-Λ) := by simp only [Λ, neg_neg]; exact (Real.exp_log hb0).symm
    rw [this]
    apply Real.exp_lt_exp.2
    simp only [ℓ] at hσ2; linarith
  · have hc : ((Finset.univ.filter fun v => β i v ≤ β (σ v) v).card : ℝ) = ∑ v, f i v (σ v) := by
      rw [Finset.natCast_card_filter]
    rw [hc]
    have h1 := hσ1 i
    have h2 := hE i
    have e : (((k : ℝ) + 1) / (2 * k) - (n : ℝ) ^ (-(1 : ℝ) / 3)) * n =
        ((k : ℝ) + 1) / (2 * k) * n - t := by
      simp only [t]
      rw [sub_mul]
      congr 1
      rw [← Real.rpow_add_one hnR.ne']; norm_num
    rw [e]; linarith

end WinningLimitAverage

theorem solution (n m k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hnk : (k : ℝ) < Real.exp (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) / (n : ℝ) ^ 4)
    (β : Fin k → Fin n → ℝ) (hβ : ∀ i, β i ∈ WinningLimitAverage.DS n m)
    (hB : ∀ i, WinningLimitAverage.dsBase m ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) <
      WinningLimitAverage.scoreSummary n (β i)) :
    ∃ β₀ ∈ WinningLimitAverage.DS n m, WinningLimitAverage.dsBase m <
        WinningLimitAverage.scoreSummary n β₀ ∧
      ∀ i, (((k : ℝ) + 1) / (2 * k) - (n : ℝ) ^ (-(1 : ℝ) / 3)) * n ≤
        ((Finset.univ.filter fun v => β i v ≤ β₀ v).card : ℝ) :=
  WinningLimitAverage.mixedDiscreteVectorDominates_aux n m k hn hk hnk β hβ hB
