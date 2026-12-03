-- Prove2me | solution 1 for KnapsackFPRAS.lemma_4_15
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:20:41.949421+00:00
-- url     : https://prove2.me/submissions/21a91a27-71ba-45d7-b097-ae1113af9388

import Mathlib
import Definitions.hex_50.hex_42.Def_KnapsackFPRAS_shiftRound

open MeasureTheory ProbabilityTheory KnapsackFPRAS

lemma kf415_floor (s' : ℝ) (J h : ℕ) (j : ℤ) :
    shiftRound s' J h j = J * s' * (((j + h) / (J : ℤ) : ℤ) : ℝ) := by
  unfold shiftRound
  rw [show ((j : ℝ) + h) / J = ((((j + h : ℤ) : ℚ) / ((J : ℕ) : ℚ) : ℚ) : ℝ) by push_cast; ring,
    Rat.floor_cast, Rat.floor_intCast_div_natCast]

lemma kf415_sum (J : ℕ) (hJ : 1 ≤ J) (j : ℤ) :
    ∑ h ∈ Finset.range J, (j + h) / (J : ℤ) = j := by
  have hJ0 : (J : ℤ) ≠ 0 := by omega
  have step : ∀ j : ℤ, ∑ h ∈ Finset.range J, (j + 1 + h) / (J : ℤ) =
      ∑ h ∈ Finset.range J, (j + h) / (J : ℤ) + 1 := by
    intro j
    have e1 := Finset.sum_range_succ (fun h : ℕ => (j + h) / (J : ℤ)) J
    have e2 := Finset.sum_range_succ' (fun h : ℕ => (j + h) / (J : ℤ)) J
    have e3 : (j + (J : ℕ)) / (J : ℤ) = j / J + 1 := by
      have := Int.add_mul_ediv_right j 1 hJ0; simpa using this
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at e1 e2
    have e4 : ∑ h ∈ Finset.range J, (j + 1 + (h : ℤ)) / (J : ℤ) =
        ∑ h ∈ Finset.range J, (j + ((h : ℤ) + 1)) / (J : ℤ) := by
      refine Finset.sum_congr rfl fun h _ => ?_; ring_nf
    rw [e4]; linarith
  have base : ∑ h ∈ Finset.range J, ((0 : ℤ) + h) / (J : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [Finset.mem_range] at hh
    exact Int.ediv_eq_zero_of_lt (by positivity) (by simpa using hh)
  induction j using Int.induction_on with
  | zero => simpa using base
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -i by ring, ih] at this
    linarith

lemma kf415_bounds (J : ℕ) (hJ : 1 ≤ J) (j : ℤ) (h : ℕ) (hh : h < J) :
    j / (J : ℤ) ≤ (j + h) / (J : ℤ) ∧ (j + h) / (J : ℤ) ≤ j / (J : ℤ) + 1 := by
  have hJ0 : (0 : ℤ) < J := by omega
  refine ⟨Int.ediv_le_ediv hJ0 (by omega), ?_⟩
  have e3 : (j + (J : ℕ)) / (J : ℤ) = j / J + 1 := by
    have := Int.add_mul_ediv_right j 1 hJ0.ne'; simpa using this
  rw [← e3]; exact Int.ediv_le_ediv hJ0 (by omega)

lemma kf415_part1 (s' : ℝ) (hs : 0 < s') (J : ℕ) (hJ : 1 ≤ J) (j : ℤ) (t : ℝ) :
    (1 / (J : ℝ)) * ∑ H : Fin J, shiftRound s' J H j = s' * j ∧
    (1 / (J : ℝ)) * ∑ H : Fin J, Real.exp (t * (shiftRound s' J H j - s' * j)) ≤
      Real.exp (t ^ 2 * ((J : ℝ) * s') ^ 2 / 8) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hmean : (1 / (J : ℝ)) * ∑ H : Fin J, shiftRound s' J H j = s' * j := by
    simp_rw [kf415_floor]
    rw [Fin.sum_univ_eq_sum_range (fun h : ℕ => (J : ℝ) * s' * (((j + h) / (J : ℤ) : ℤ) : ℝ)) J,
      ← Finset.mul_sum, ← Int.cast_sum, kf415_sum J hJ j]
    field_simp
  refine ⟨hmean, ?_⟩
  set X : Fin J → ℝ := fun H => shiftRound s' J H j - s' * j with hX
  set ν : Measure (Fin J) := (J : ENNReal)⁻¹ • Measure.count with hν
  have hνs : ∀ x : Fin J, ν.real {x} = 1 / (J : ℝ) := by
    intro x
    simp [hν, Measure.real, ENNReal.toReal_inv]
  have : IsProbabilityMeasure ν := by
    constructor
    simp only [hν, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : J ≠ 0)) (by simp)
  have hint : ∀ f : Fin J → ℝ, ∫ x, f x ∂ν = (1 / (J : ℝ)) * ∑ x, f x := by
    intro f
    rw [integral_fintype (Integrable.of_finite), Finset.mul_sum]
    simp [hνs]
  set a : ℝ := s' * ((J : ℝ) * ((j / (J : ℤ) : ℤ) : ℝ) - j) with ha
  have hb : ∀ᵐ x ∂ν, X x ∈ Set.Icc a (a + J * s') := by
    refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨b1, b2⟩ := kf415_bounds J hJ j x x.isLt
    have c1 : ((j / (J : ℤ) : ℤ) : ℝ) ≤ (((j + (x : ℕ)) / (J : ℤ) : ℤ) : ℝ) := by exact_mod_cast b1
    have c2 : (((j + (x : ℕ)) / (J : ℤ) : ℤ) : ℝ) ≤ ((j / (J : ℤ) : ℤ) : ℝ) + 1 := by
      exact_mod_cast b2
    simp only [hX, kf415_floor, ha, Set.mem_Icc]
    constructor <;> nlinarith [mul_pos hs hJr]
  have hc : ν[X] = 0 := by
    rw [hint]
    simp only [hX, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    rw [hmean]; field_simp; ring
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (Measurable.of_discrete (f := X)).aemeasurable hb hc
  have hm := hsg.mgf_le t
  rw [mgf, hint] at hm
  refine hm.trans_eq ?_
  congr 1
  have : ‖a + J * s' - a‖₊ = ((J : ℝ) * s').toNNReal := by
    rw [add_sub_cancel_left]; ext; simp [abs_of_pos (mul_pos hJr hs), (mul_pos hJr hs).le, hs.le]
  rw [this]
  push_cast
  rw [Real.coe_toNNReal _ (mul_pos hJr hs).le]
  ring

lemma kf415_condExp {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ mΩ) (J : ℕ)
    (H : Ω → Fin J) (hH : @Measurable Ω (Fin J) mΩ _ H) (hunif : ∀ h : Fin J, μ.real (H ⁻¹' {h}) = 1 / (J : ℝ))
    (hind : Indep (MeasurableSpace.comap H inferInstance) 𝒢 μ)
    (j : Ω → ℤ) (hj : Measurable[𝒢] j) (F : Fin J → ℤ → ℝ) (C : ℝ) (hC : ∀ h k, |F h k| ≤ C) :
    μ[fun ω => F (H ω) (j ω) | 𝒢] =ᵐ[μ] fun ω => (1 / (J : ℝ)) * ∑ h, F h (j ω) := by
  classical
  set f : Fin J → Ω → ℝ := fun h ω => F h (j ω) with hf
  set g : Fin J → Ω → ℝ := fun h => (H ⁻¹' {h}).indicator 1 with hg
  have hfm : ∀ h, StronglyMeasurable[𝒢] (f h) := fun h =>
    ((measurable_of_countable (F h)).comp hj).stronglyMeasurable
  have hfi : ∀ h, Integrable (f h) μ := fun h =>
    Integrable.of_bound ((hfm h).mono h𝒢).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by simpa [hf, Real.norm_eq_abs] using hC h (j ω))
  have hHs : ∀ h : Fin J, MeasurableSet[MeasurableSpace.comap H inferInstance] (H ⁻¹' {h}) :=
    fun h => ⟨{h}, measurableSet_singleton _, rfl⟩
  have hgm : ∀ h, StronglyMeasurable[MeasurableSpace.comap H inferInstance] (g h) := fun h =>
    (measurable_const.indicator (hHs h)).stronglyMeasurable
  have hgi : ∀ h, Integrable (g h) μ := fun h =>
    (integrable_const (1 : ℝ)).indicator (hH (measurableSet_singleton h))
  have hfgi : ∀ h, Integrable (f h * g h) μ := fun h => by
    have : f h * g h = (H ⁻¹' {h}).indicator (f h) := by
      ext ω; simp only [hg, Pi.mul_apply, Set.indicator_apply]; split_ifs <;> simp
    rw [this]; exact (hfi h).indicator (hH (measurableSet_singleton h))
  have hdec : (fun ω => F (H ω) (j ω)) = ∑ h, f h * g h := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (H ω)]
    · simp [hf, hg]
    · intro b _ hb; simp [hg, Ne.symm hb]
    · simp
  have hg_ce : ∀ h, μ[g h | 𝒢] =ᵐ[μ] fun _ => 1 / (J : ℝ) := by
    intro h
    refine (condExp_indep_eq hH.comap_le h𝒢 (hgm h) hind).trans ?_
    refine Filter.Eventually.of_forall fun _ => ?_
    simp only [hg]
    rw [integral_indicator_one (hH (measurableSet_singleton h)), hunif]
  have hfg_ce : ∀ h, μ[f h * g h | 𝒢] =ᵐ[μ] fun ω => f h ω * (1 / (J : ℝ)) := by
    intro h
    refine (condExp_mul_of_stronglyMeasurable_left (hfm h) (hfgi h) (hgi h)).trans ?_
    filter_upwards [hg_ce h] with ω hω
    simp [hω]
  have hall : ∀ᵐ ω ∂μ, ∀ h, μ[f h * g h | 𝒢] ω = f h ω * (1 / (J : ℝ)) :=
    ae_all_iff.mpr hfg_ce
  rw [hdec]
  filter_upwards [condExp_finsetSum (fun h _ => hfgi h) 𝒢, hall] with ω h1 h2
  rw [h1, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [h2 h]; ring

lemma kf415_err_bound (s' : ℝ) (hs : 0 < s') (J : ℕ) (hJ : 1 ≤ J) (h : Fin J) (k : ℤ) :
    |shiftRound s' J h k - s' * k| ≤ J * s' := by
  obtain ⟨b1, b2⟩ := kf415_bounds J hJ k h h.isLt
  have hJ0 : (0 : ℤ) < J := by omega
  have e := Int.emod_add_mul_ediv k J
  have r0 := Int.emod_nonneg k hJ0.ne'
  have r1 := Int.emod_lt_of_pos k hJ0
  have c1 : ((k / (J : ℤ) : ℤ) : ℝ) ≤ (((k + (h : ℕ)) / (J : ℤ) : ℤ) : ℝ) := by exact_mod_cast b1
  have c2 : (((k + (h : ℕ)) / (J : ℤ) : ℤ) : ℝ) ≤ ((k / (J : ℤ) : ℤ) : ℝ) + 1 := by
    exact_mod_cast b2
  have e' : (k : ℝ) = ((k % (J : ℤ) : ℤ) : ℝ) + J * ((k / (J : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast e.symm
  have r0' : (0 : ℝ) ≤ ((k % (J : ℤ) : ℤ) : ℝ) := by exact_mod_cast r0
  have r1' : ((k % (J : ℤ) : ℤ) : ℝ) < J := by exact_mod_cast r1
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [kf415_floor, abs_le]
  constructor <;> nlinarith [mul_pos hs hJr]

theorem solution :
    (∀ (s' : ℝ), 0 < s' → ∀ (J : ℕ), 1 ≤ J → ∀ (j : ℤ) (t : ℝ),
      (1 / (J : ℝ)) * ∑ H : Fin J, shiftRound s' J H j = s' * j ∧
      (1 / (J : ℝ)) * ∑ H : Fin J, Real.exp (t * (shiftRound s' J H j - s' * j)) ≤
        Real.exp (t ^ 2 * ((J : ℝ) * s') ^ 2 / 8)) ∧
    (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (𝒢 : MeasurableSpace Ω), 𝒢 ≤ mΩ →
      ∀ (s' : ℝ), 0 < s' → ∀ (J : ℕ), 1 ≤ J →
      ∀ (H : Ω → Fin J), Measurable H → (∀ h : Fin J, μ.real (H ⁻¹' {h}) = 1 / (J : ℝ)) →
      Indep (MeasurableSpace.comap H inferInstance) 𝒢 μ →
      ∀ (j : Ω → ℤ), Measurable[𝒢] j → ∀ t : ℝ,
        μ[fun ω => shiftRound s' J (H ω) (j ω) - s' * j ω | 𝒢] =ᵐ[μ] 0 ∧
        μ[fun ω => Real.exp (t * (shiftRound s' J (H ω) (j ω) - s' * j ω)) | 𝒢] ≤ᵐ[μ]
          fun _ => Real.exp (t ^ 2 * ((J : ℝ) * s') ^ 2 / 8)) := by
  refine ⟨kf415_part1, ?_⟩
  intro Ω mΩ μ _ 𝒢 h𝒢 s' hs J hJ H hH hunif hind j hj t
  have hH' : @Measurable Ω (Fin J) mΩ _ H := hH.mono h𝒢 le_rfl
  constructor
  · have := kf415_condExp (mΩ := mΩ) μ 𝒢 h𝒢 J H hH' hunif hind j hj
      (fun h k => shiftRound s' J h k - s' * k) (J * s') (kf415_err_bound s' hs J hJ)
    refine this.trans (Filter.Eventually.of_forall fun ω => ?_)
    have hm := (kf415_part1 s' hs J hJ (j ω) t).1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, Pi.zero_apply]
    rw [hm]
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
    field_simp; ring
  · have := kf415_condExp (mΩ := mΩ) μ 𝒢 h𝒢 J H hH' hunif hind j hj
      (fun h k => Real.exp (t * (shiftRound s' J h k - s' * k))) (Real.exp (|t| * (J * s')))
      (fun h k => by
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        calc t * (shiftRound s' J h k - s' * k) ≤ |t * (shiftRound s' J h k - s' * k)| :=
              le_abs_self _
          _ = |t| * |shiftRound s' J h k - s' * k| := abs_mul _ _
          _ ≤ |t| * (J * s') := by
              gcongr; exact kf415_err_bound s' hs J hJ h k)
    filter_upwards [this] with ω hω
    rw [hω]
    exact (kf415_part1 s' hs J hJ (j ω) t).2
