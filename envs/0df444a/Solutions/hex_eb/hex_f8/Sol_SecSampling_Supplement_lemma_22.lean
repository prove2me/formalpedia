-- Prove2me | solution 1 for SecSampling.Supplement.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:04:46.498625+00:00
-- url     : https://prove2.me/submissions/521021b0-1e41-4589-8d18-bd94dbe73f1c

import Definitions.hex_a4.hex_8f.Def_SecSampling_Supplement_ROSp

open Filter Set Topology

open SecSampling
open SecSampling.Supplement

/-- **Lemma 22 (corrected)** (Correa et al., arXiv:2011.07869v1, p.34, PDF p.35;
derivation p.35, PDF p.36). There is a unique positive `c` satisfying
`∫₀¹ (exp(c x)-1)/x dx = 1`; when Eq. (1) is evaluated at `t'_i=1-c/i`, it tends as `p→1⁻` to
Samuels' constant
`exp(-c) + (exp(c)-1-c) ∫₁^∞ x⁻¹ exp(-c x) dx`.

**Formalization Note.** The displayed Eq. (10) prints the coefficient `exp(-c)-1-c`, but the
paper's derivation on the next page obtains `exp(c)-1-c`; only the latter yields the stated
approximately `0.5801`. The theorem records that evidenced correction. Sequence indices are
shifted by one (`tPrime c 0 = 1-c`). The left-neighbourhood filter is the genuine limit
`p → 1⁻`, not a liminf bound. -/
theorem solution :
    ∃! c : ℝ, IsSamuelsC c ∧
      Tendsto (fun p : ℝ => eqOne p (tPrime c)) (nhdsWithin 1 (Iio 1))
        (nhds (samuelsGamma c)) := by
          set_option maxHeartbeats 4000000 in
          · have hC : ∃! c : ℝ, IsSamuelsC c := by
                set d : ℝ → ℝ := dslope Real.exp 0 with hd
                have hdne : ∀ t : ℝ, t ≠ 0 → d t = (Real.exp t - 1) / t := by
                  intro t ht
                  rw [hd, dslope_of_ne _ ht, slope_def_field]
                  simp
                have hdc : Continuous d := by
                  rw [continuous_iff_continuousAt]; intro t
                  by_cases ht : t = 0
                  · subst ht; exact continuousAt_dslope_same.2 Real.differentiableAt_exp
                  · exact (continuousAt_dslope_of_ne ht).2 Real.continuous_exp.continuousAt
                have hd0 : d 0 = 1 := by
                  rw [hd, dslope_same]; simp
                have hdge : ∀ t : ℝ, 0 ≤ t → 1 ≤ d t := by
                  intro t ht
                  rcases ht.eq_or_lt with h | h
                  · rw [← h, hd0]
                  · rw [hdne t h.ne', le_div_iff₀ h]
                    linarith [Real.add_one_le_exp t]
                set K : ℝ → ℝ := fun κ => ∫ t in (0:ℝ)..κ, d t with hK
                have hKc : Continuous K := by
                  rw [continuous_iff_continuousAt]; intro b
                  exact (hdc.integral_hasStrictDerivAt 0 b).hasDerivAt.continuousAt
                have hKmono : StrictMonoOn K (Ici 0) := by
                  apply strictMonoOn_of_deriv_pos (convex_Ici 0) hKc.continuousOn
                  intro x hx
                  rw [interior_Ici] at hx
                  rw [hK, (hdc.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv]
                  linarith [hdge x (le_of_lt hx)]
                have hK0 : K 0 = 0 := by simp [hK]
                have hK2 : 1 < K 2 := by
                  have : (∫ t in (0:ℝ)..2, (1:ℝ)) ≤ K 2 := by
                    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                      (hdc.intervalIntegrable _ _)
                    intro t ht; exact hdge t ht.1
                  simp at this; linarith
                have hrel : ∀ c : ℝ, 0 < c →
                    (∫ x in (0 : ℝ)..1, (Real.exp (c * x) - 1) / x) = K c := by
                  intro c hc
                  have h1 : (∫ x in (0 : ℝ)..1, (Real.exp (c * x) - 1) / x)
                      = ∫ x in (0 : ℝ)..1, c * d (c * x) := by
                    apply intervalIntegral.integral_congr_ae
                    refine Filter.Eventually.of_forall (fun x hx => ?_)
                    rw [uIoc_of_le zero_le_one] at hx
                    have hx0 : x ≠ 0 := hx.1.ne'
                    rw [hdne _ (mul_ne_zero hc.ne' hx0)]
                    field_simp
                  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc.ne']
                  simp [hK]
                  field_simp
                obtain ⟨c, hcI, hcK⟩ : ∃ c ∈ Icc (0:ℝ) 2, K c = 1 := by
                  have := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hKc.continuousOn
                  exact this ⟨by rw [hK0]; norm_num, hK2.le⟩
                have hcpos : 0 < c := by
                  rcases hcI.1.eq_or_lt with h | h
                  · rw [← h, hK0] at hcK; norm_num at hcK
                  · exact h
                refine ⟨c, ⟨hcpos, by rw [hrel c hcpos, hcK]⟩, ?_⟩
                rintro y ⟨hy0, hy⟩
                rw [hrel y hy0] at hy
                exact hKmono.injOn (le_of_lt hy0) (le_of_lt hcpos) (hy.trans hcK.symm)
            have hL : ∀ c : ℝ, IsSamuelsC c →
                Tendsto (fun p : ℝ => eqOne p (tPrime c)) (nhdsWithin 1 (Iio 1))
                  (nhds (samuelsGamma c)) := by
              set_option maxHeartbeats 4000000 in
              · intro c hc
                obtain ⟨hc0, hG⟩ := hc
                have L5 : ∀ g : ℕ → ℝ, Summable (fun i => |g i|) → ∀ ε : ℝ, 0 < ε →
                    ∑' i, g i = ∫ σ in Ioi (0:ℝ), g ⌊σ / ε⌋₊ / ε := by
                  intro g hg ε hε
                  have hfl : ∀ (i : ℕ) (x : ℝ), x ∈ Ico (i:ℝ) (i+1) → ⌊x⌋₊ = i := fun i x hx =>
                    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) hx.1)).2 hx
                  have hon : ∀ i : ℕ, EqOn (fun x : ℝ => g ⌊x⌋₊) (fun _ => g i) (Ico (i:ℝ) (i+1)) :=
                    fun i x hx => by simp only [hfl i x hx]
                  have hint : ∀ i : ℕ, ∫ x in Ico (i:ℝ) (i+1), g ⌊x⌋₊ = g i := by
                    intro i
                    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico (hon i)]
                    simp [MeasureTheory.measureReal_def, Real.volume_Ico]
                  have hintn : ∀ i : ℕ, ∫ x in Ico (i:ℝ) (i+1), ‖g ⌊x⌋₊‖ = |g i| := by
                    intro i
                    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico
                      (fun x hx => by simp only [hfl i x hx] : EqOn (fun x : ℝ => ‖g ⌊x⌋₊‖) (fun _ => ‖g i‖) _)]
                    simp [MeasureTheory.measureReal_def, Real.volume_Ico]
                  have hunion : (⋃ i : ℕ, Ico (i:ℝ) (i+1)) = Ici 0 := by
                    ext x
                    simp only [mem_iUnion, mem_Ico, mem_Ici]
                    constructor
                    · rintro ⟨i, hi, -⟩; exact le_trans (Nat.cast_nonneg i) hi
                    · intro hx; exact ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩
                  have hdisj : Pairwise (Function.onFun Disjoint fun i : ℕ => Ico (i:ℝ) (i+1)) := by
                    intro i j hij
                    rw [Function.onFun, Set.disjoint_left]
                    intro x hi hj
                    exact hij ((hfl i x hi).symm.trans (hfl j x hj))
                  have hIon : MeasureTheory.IntegrableOn (fun x : ℝ => g ⌊x⌋₊) (⋃ i : ℕ, Ico (i:ℝ) (i+1)) := by
                    refine MeasureTheory.integrableOn_iUnion_of_summable_integral_norm (fun i => ?_) ?_
                    · exact (MeasureTheory.integrableOn_congr_fun (hon i).symm measurableSet_Ico).1
                        (MeasureTheory.integrableOn_const (by simp [Real.volume_Ico]))
                    · simp only [hintn]; exact hg
                  have hs := MeasureTheory.hasSum_integral_iUnion (fun i => measurableSet_Ico) hdisj hIon
                  simp only [hint, hunion] at hs
                  have hcore : ∫ s in Ioi (0:ℝ), g ⌊s⌋₊ = ∑' i, g i := by
                    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi, hs.tsum_eq]
                  rw [MeasureTheory.integral_div]
                  have hsc := MeasureTheory.integral_comp_mul_left_Ioi (fun x => g ⌊x⌋₊) 0 (inv_pos.2 hε)
                  simp only [mul_zero, inv_inv, smul_eq_mul] at hsc
                  have : (fun σ : ℝ => g ⌊σ / ε⌋₊) = fun σ => g ⌊ε⁻¹ * σ⌋₊ := by
                    ext σ; rw [div_eq_inv_mul]
                  rw [this, hsc, hcore]
                  field_simp
                set J : ℝ → ℕ → ℝ := fun δ i => ∫ u in (0:ℝ)..1,
                    (1 - (1 - u) * ∑ j ∈ Finset.range (i + 1), δ / (1 - δ * u) ^ (j + 1)) with hJ
                set H : ℝ → ℝ := fun κ => ∫ u in (0:ℝ)..1,
                    (1 - (1 - u) * ((Real.exp (κ * u) - 1) / u)) with hH
                set term : ℝ → ℕ → ℝ := fun p i => p ^ i * (1 - max p (tPrime c i) -
                  ∫ x in max p (tPrime c i)..1,
                    ∑ j ∈ Finset.range (i + 1), (x - max p (tPrime c i)) / x ^ (j + 1)) with hterm
                have heq : ∀ p, eqOne p (tPrime c) = ∑' i, term p i := fun p => rfl
                have L1 : ∀ p : ℝ, 1/2 < p → p < 1 → ∀ i : ℕ,
                    term p i = p ^ i * min (1 - p) (c / (i + 1)) * J (min (1 - p) (c / (i + 1))) i := by
                  intro p hp1 hp2 i
                  have hi : (0:ℝ) < (i:ℝ) + 1 := by positivity
                  set δ := min (1 - p) (c / ((i:ℝ) + 1)) with hδ
                  have hδpos : 0 < δ := lt_min (by linarith) (div_pos hc0 hi)
                  have hδle : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (by linarith)
                  have hm : max p (tPrime c i) = 1 - δ := by
                    simp only [tPrime, hδ]
                    rcases le_total (1 - p) (c / ((i:ℝ) + 1)) with h | h
                    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
                    · rw [min_eq_right h, max_eq_right (by linarith)]
                  have hpos : ∀ u ∈ uIcc (0:ℝ) 1, 0 < 1 - δ * u := by
                    intro u hu
                    rw [uIcc_of_le zero_le_one] at hu
                    have := mul_le_mul_of_nonneg_left hu.2 hδpos.le; linarith [hu.1]
                  have hint : IntervalIntegrable
                      (fun u : ℝ => (1 - u) * ∑ j ∈ Finset.range (i + 1), δ / (1 - δ * u) ^ (j + 1))
                      MeasureTheory.volume 0 1 := by
                    apply ContinuousOn.intervalIntegrable
                    apply ContinuousOn.mul (by fun_prop)
                    apply continuousOn_finsetSum
                    intro j _
                    apply ContinuousOn.div continuousOn_const (by fun_prop)
                    intro u hu
                    exact pow_ne_zero _ (hpos u hu).ne'
                  have hsub : (∫ x in (1 - δ)..1,
                      ∑ j ∈ Finset.range (i + 1), (x - (1 - δ)) / x ^ (j + 1)) =
                      δ * ∫ u in (0:ℝ)..1,
                        (1 - u) * ∑ j ∈ Finset.range (i + 1), δ / (1 - δ * u) ^ (j + 1) := by
                    have h := intervalIntegral.integral_comp_sub_mul
                      (fun x : ℝ => ∑ j ∈ Finset.range (i + 1), (x - (1 - δ)) / x ^ (j + 1))
                      (a := 0) (b := 1) hδpos.ne' 1
                    simp only [mul_one, mul_zero, sub_zero, smul_eq_mul] at h
                    have h2 : (∫ x in (1 - δ)..1,
                        ∑ j ∈ Finset.range (i + 1), (x - (1 - δ)) / x ^ (j + 1)) = δ * (δ⁻¹ * ∫ x in (1 - δ)..1,
                        ∑ j ∈ Finset.range (i + 1), (x - (1 - δ)) / x ^ (j + 1)) := by
                      field_simp
                    rw [h2, ← h]
                    congr 1
                    apply intervalIntegral.integral_congr
                    intro u _
                    simp only
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro j _
                    ring
                  have hJ' : J δ i = 1 - ∫ u in (0:ℝ)..1,
                        (1 - u) * ∑ j ∈ Finset.range (i + 1), δ / (1 - δ * u) ^ (j + 1) := by
                    simp only [hJ]
                    rw [intervalIntegral.integral_sub intervalIntegrable_const hint]
                    simp
                  simp only [hterm]
                  rw [hm, hsub, hJ']
                  ring
                have Bpt : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1/2 → ∀ i : ℕ, δ * (i + 1) ≤ c → ∀ u ∈ Set.uIoc (0:ℝ) 1,
                    ‖(1 - (1 - u) * ∑ j ∈ Finset.range (i + 1),
                      δ / (1 - δ * u) ^ (j + 1))‖ ≤ 1 + c * Real.exp (2 * c) := by
                  intro δ hδ0 hδ1 i hi
                  intro u hu
                  rw [Set.uIoc_of_le zero_le_one] at hu
                  obtain ⟨hu0, hu1⟩ := hu
                  set x := δ * u with hx
                  have hx0 : 0 ≤ x := mul_nonneg hδ0 hu0.le
                  have hxδ : x ≤ δ := by have := mul_le_mul_of_nonneg_left hu1 hδ0; linarith
                  have hy : 0 < 1 - x := by linarith
                  have hinv : 1 / (1 - x) ≤ Real.exp (2 * δ) := by
                    have h1 : 1 / (1 - x) = 1 + x / (1 - x) := by field_simp; ring
                    have h2 : x / (1 - x) ≤ 2 * δ := by
                      rw [div_le_iff₀ hy]; linarith [mul_le_mul_of_nonneg_left (show x ≤ 1/2 by linarith) hδ0]
                    rw [h1]
                    calc 1 + x / (1 - x) ≤ Real.exp (x / (1 - x)) := by
                          linarith [Real.add_one_le_exp (x / (1 - x))]
                      _ ≤ Real.exp (2 * δ) := Real.exp_le_exp.2 h2
                  have hterm : ∀ j ∈ Finset.range (i + 1), δ / (1 - x) ^ (j + 1) ≤ δ * Real.exp (2 * c) := by
                    intro j hj
                    have hj' : (j:ℝ) + 1 ≤ (i:ℝ) + 1 := by
                      have : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
                      have : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast this
                      linarith
                    have hp : 1 / (1 - x) ^ (j + 1) ≤ Real.exp (2 * c) := by
                      rw [one_div, ← inv_pow, ← one_div]
                      calc (1 / (1 - x)) ^ (j + 1) ≤ (Real.exp (2 * δ)) ^ (j + 1) :=
                            pow_le_pow_left₀ (by positivity) hinv _
                        _ = Real.exp (2 * δ * ((j:ℝ) + 1)) := by
                            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
                        _ ≤ Real.exp (2 * c) := by
                            apply Real.exp_le_exp.2
                            linarith [mul_le_mul_of_nonneg_left hj' hδ0]
                    calc δ / (1 - x) ^ (j + 1) = δ * (1 / (1 - x) ^ (j + 1)) := by ring
                      _ ≤ δ * Real.exp (2 * c) := mul_le_mul_of_nonneg_left hp hδ0
                  have hS : ∑ j ∈ Finset.range (i + 1), δ / (1 - x) ^ (j + 1) ≤ c * Real.exp (2 * c) := by
                    calc ∑ j ∈ Finset.range (i + 1), δ / (1 - x) ^ (j + 1)
                        ≤ ∑ j ∈ Finset.range (i + 1), δ * Real.exp (2 * c) := Finset.sum_le_sum hterm
                      _ = ((i:ℝ) + 1) * (δ * Real.exp (2 * c)) := by
                          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
                      _ = (δ * ((i:ℝ) + 1)) * Real.exp (2 * c) := by ring
                      _ ≤ c * Real.exp (2 * c) := mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
                  have hS0 : 0 ≤ ∑ j ∈ Finset.range (i + 1), δ / (1 - x) ^ (j + 1) :=
                    Finset.sum_nonneg (fun j _ => div_nonneg hδ0 (pow_nonneg hy.le _))
                  have hA0 : 0 ≤ (1 - u) * ∑ j ∈ Finset.range (i + 1), δ / (1 - x) ^ (j + 1) :=
                    mul_nonneg (by linarith) hS0
                  have hA1 : (1 - u) * ∑ j ∈ Finset.range (i + 1), δ / (1 - x) ^ (j + 1)
                      ≤ c * Real.exp (2 * c) := by
                    calc (1 - u) * ∑ j ∈ Finset.range (i + 1), δ / (1 - x) ^ (j + 1)
                        ≤ 1 * ∑ j ∈ Finset.range (i + 1), δ / (1 - x) ^ (j + 1) :=
                          mul_le_mul_of_nonneg_right (by linarith) hS0
                      _ ≤ c * Real.exp (2 * c) := by linarith
                  rw [Real.norm_eq_abs, abs_le]
                  constructor <;> linarith [mul_nonneg hc0.le (Real.exp_pos (2 * c)).le]
                have L2 : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1/2 → ∀ i : ℕ, δ * (i + 1) ≤ c →
                    |J δ i| ≤ 1 + c * Real.exp (2 * c) := by
                  intro δ hδ0 hδ1 i hi
                  have := intervalIntegral.norm_integral_le_of_norm_le_const (Bpt δ hδ0 hδ1 i hi)
                  simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at this
                  exact this
                have L3 : ∀ (δ : ℝ → ℝ) (n : ℝ → ℕ) (κ : ℝ), 0 ≤ κ →
                    Tendsto δ (𝓝[<] 1) (𝓝 0) →
                    (∀ᶠ p in 𝓝[<] 1, 0 < δ p ∧ δ p ≤ 1/2 ∧ δ p * (n p + 1) ≤ c) →
                    Tendsto (fun p => δ p * (n p + 1)) (𝓝[<] 1) (𝓝 κ) →
                    Tendsto (fun p => J (δ p) (n p)) (𝓝[<] 1) (𝓝 (H κ)) := by
                  intro δ n κ hκ hδ hev hprod
                  simp only [hJ, hH]
                  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
                    (fun _ => 1 + c * Real.exp (2 * c))
                  · filter_upwards [hev] with p hp
                    apply Measurable.aestronglyMeasurable
                    fun_prop
                  · filter_upwards [hev] with p hp
                    exact Filter.Eventually.of_forall (fun u hu => Bpt (δ p) hp.1.le hp.2.1 (n p) hp.2.2 u hu)
                  · exact intervalIntegrable_const
                  · refine Filter.Eventually.of_forall (fun u hu => ?_)
                    rw [Set.uIoc_of_le zero_le_one] at hu
                    have hu0 : 0 < u := hu.1
                    have hu1 : u ≤ 1 := hu.2
                    -- eventual closed form
                    have hclosed : ∀ᶠ p in 𝓝[<] (1:ℝ),
                        (1 - (1 - u) * ∑ j ∈ Finset.range (n p + 1), δ p / (1 - δ p * u) ^ (j + 1)) =
                        1 - (1 - u) * ((Real.exp ((n p + 1 : ℝ) * (-Real.log (1 - δ p * u))) - 1) / u) := by
                      filter_upwards [hev] with p hp
                      obtain ⟨hδ0, hδ1, hδn⟩ := hp
                      have hx0 : 0 < δ p * u := by positivity
                      have hxd : δ p * u ≤ δ p := by have := mul_le_mul_of_nonneg_left hu1 hδ0.le; linarith
                      have hx1 : 0 < 1 - δ p * u := by linarith
                      set y := (1 - δ p * u)⁻¹ with hy
                      have hy1 : y ≠ 1 := by
                        rw [hy]; intro h
                        have : 1 - δ p * u = 1 := by
                          have := congrArg (·⁻¹) h; simpa using this
                        linarith
                      have hexp : Real.exp ((n p + 1 : ℝ) * (-Real.log (1 - δ p * u))) = y ^ (n p + 1) := by
                        rw [← Real.log_inv, hy]
                        have : ((n p : ℝ) + 1) = ((n p + 1 : ℕ) : ℝ) := by push_cast; ring
                        rw [this, Real.exp_nat_mul, Real.exp_log (by positivity)]
                      rw [hexp]
                      congr 2
                      have hterm : ∀ j ∈ Finset.range (n p + 1),
                          δ p / (1 - δ p * u) ^ (j + 1) = δ p * y * y ^ j := by
                        intro j _
                        rw [hy, pow_succ, inv_pow]; field_simp
                      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hy1]
                      have hym : y - 1 = δ p * u * y := by
                        rw [hy]; field_simp; ring
                      rw [hym]
                      have hy0 : 0 < y := by positivity
                      field_simp
                    refine Tendsto.congr' (EventuallyEq.symm hclosed) ?_
                    apply Tendsto.const_sub
                    apply Tendsto.const_mul
                    apply Tendsto.div_const
                    apply Tendsto.sub_const
                    have hL : Tendsto (fun p => ((n p : ℝ) + 1) * (-Real.log (1 - δ p * u))) (𝓝[<] 1)
                        (𝓝 (κ * u)) := by
                      have hlow : Tendsto (fun p => δ p * ((n p : ℝ) + 1) * u) (𝓝[<] 1) (𝓝 (κ * u)) :=
                        hprod.mul_const u
                      have hup : Tendsto (fun p => δ p * ((n p : ℝ) + 1) * u / (1 - δ p * u)) (𝓝[<] 1)
                          (𝓝 (κ * u)) := by
                        have := (hprod.mul_const u).div (tendsto_const_nhds.sub (hδ.mul_const u))
                          (by simp : (1:ℝ) - 0 * u ≠ 0)
                        simp only [mul_zero, zero_mul, sub_zero, div_one] at this
                        exact this
                      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
                      · filter_upwards [hev] with p hp
                        obtain ⟨hδ0, hδ1, hδn⟩ := hp
                        have hx1 : 0 < 1 - δ p * u := by have := mul_le_mul_of_nonneg_left hu1 hδ0.le; linarith
                        have := Real.log_le_sub_one_of_pos hx1
                        have hN : (0:ℝ) ≤ (n p : ℝ) + 1 := by positivity
                        have := mul_le_mul_of_nonneg_left (show δ p * u ≤ -Real.log (1 - δ p * u) by linarith) hN; linarith
                      · filter_upwards [hev] with p hp
                        obtain ⟨hδ0, hδ1, hδn⟩ := hp
                        have hx1 : 0 < 1 - δ p * u := by have := mul_le_mul_of_nonneg_left hu1 hδ0.le; linarith
                        have h := Real.log_le_sub_one_of_pos (inv_pos.2 hx1)
                        rw [Real.log_inv] at h
                        have heq : (1 - δ p * u)⁻¹ - 1 = δ p * u / (1 - δ p * u) := by
                          field_simp; ring
                        rw [heq] at h
                        have hN : (0:ℝ) ≤ (n p : ℝ) + 1 := by positivity
                        calc ((n p : ℝ) + 1) * (-Real.log (1 - δ p * u))
                            ≤ ((n p : ℝ) + 1) * (δ p * u / (1 - δ p * u)) :=
                              mul_le_mul_of_nonneg_left h hN
                          _ = δ p * ((n p : ℝ) + 1) * u / (1 - δ p * u) := by ring
                    exact (Real.continuous_exp.tendsto _).comp hL
                have L7 : ∫ σ in Ioi (0:ℝ), Real.exp (-σ) * min 1 (c / σ) * H (min σ c)
                    = samuelsGamma c := by
                  open MeasureTheory in
                  (set k : ℝ → ℝ := fun t => (Real.exp t - 1) / t with hk
                   have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
                     rw [ae_iff]; simp
                   have hdsl : Continuous (dslope Real.exp 0) := by
                     rw [continuous_iff_continuousAt]
                     intro x
                     rcases eq_or_ne x 0 with rfl | hx
                     · exact continuousAt_dslope_same.2 (Real.differentiable_exp 0)
                     · exact (continuousAt_dslope_of_ne hx).2 Real.continuous_exp.continuousAt
                   have hk_int : ∀ a b, IntervalIntegrable k volume a b := by
                     intro a b
                     refine (hdsl.intervalIntegrable a b).congr_ae ?_
                     refine ae_restrict_of_ae (hae.mono fun t ht => ?_)
                     rw [dslope_of_ne _ ht, slope_def_field]
                     simp [hk]
                   set K : ℝ → ℝ := fun κ => ∫ t in (0:ℝ)..κ, k t with hK
                   have hKc : Continuous K := intervalIntegral.continuous_primitive hk_int 0
                   have hkmeas : Measurable k := (Real.measurable_exp.sub_const 1).div measurable_id
                   have hKd : ∀ σ : ℝ, σ ≠ 0 → HasDerivAt K (k σ) σ := by
                     intro σ hσ
                     refine intervalIntegral.integral_hasDerivAt_right (hk_int 0 σ)
                       ⟨univ, univ_mem, hkmeas.aestronglyMeasurable⟩ ?_
                     exact ((Real.continuous_exp.sub continuous_const).continuousAt).div continuousAt_id hσ
                   have hsub : ∀ κ : ℝ, 0 < κ → ∫ u in (0:ℝ)..1, (Real.exp (κ * u) - 1) / u = K κ := by
                     intro κ hκ
                     have h1 : (fun u : ℝ => (Real.exp (κ * u) - 1) / u) = fun u => κ * k (κ * u) := by
                       funext u
                       rcases eq_or_ne u 0 with rfl | hu
                       · simp [hk]
                       · simp only [hk]; field_simp
                     rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
                       (fun t => k t) hκ.ne']
                     simp only [mul_zero, mul_one, smul_eq_mul, hK]
                     field_simp
                   have hHf : ∀ κ : ℝ, 0 < κ → H κ = (Real.exp κ - 1) / κ - K κ := by
                     intro κ hκ
                     have h1 : (fun u : ℝ => 1 - (1 - u) * ((Real.exp (κ * u) - 1) / u)) =
                         fun u => (1 - (Real.exp (κ * u) - 1) / u) + (Real.exp (κ * u) - 1) := by
                       funext u
                       rcases eq_or_ne u 0 with rfl | hu
                       · simp
                       · field_simp; ring
                     have hi1 : IntervalIntegrable (fun u : ℝ => (Real.exp (κ * u) - 1) / u) volume 0 1 := by
                       have : (fun u : ℝ => (Real.exp (κ * u) - 1) / u) = fun u => κ * k (κ * u) := by
                         funext u
                         rcases eq_or_ne u 0 with rfl | hu
                         · simp [hk]
                         · simp only [hk]; field_simp
                       rw [this]
                       have hcont : Continuous fun u : ℝ => κ * dslope Real.exp 0 (κ * u) :=
                         continuous_const.mul (hdsl.comp (continuous_const_mul κ))
                       refine (hcont.intervalIntegrable (μ := volume) 0 1).congr_ae ?_
                       refine ae_restrict_of_ae (hae.mono fun t ht => ?_)
                       have : κ * t ≠ 0 := mul_ne_zero hκ.ne' ht
                       simp only [dslope_of_ne _ this, slope_def_field, hk]
                       simp
                     have hi2 : IntervalIntegrable (fun u : ℝ => Real.exp (κ * u) - 1) volume 0 1 :=
                       (by fun_prop : Continuous fun u : ℝ => Real.exp (κ * u) - 1).intervalIntegrable 0 1
                     have hexp : ∫ u in (0:ℝ)..1, Real.exp (κ * u) = (Real.exp κ - 1) / κ := by
                       rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) hκ.ne', integral_exp]
                       simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
                       field_simp
                     rw [hH]
                     simp only
                     rw [h1, intervalIntegral.integral_add (intervalIntegrable_const.sub hi1) hi2,
                       intervalIntegral.integral_sub intervalIntegrable_const hi1,
                       intervalIntegral.integral_sub
                         ((by fun_prop : Continuous fun u : ℝ => Real.exp (κ * u)).intervalIntegrable 0 1)
                         intervalIntegrable_const, hexp, hsub κ hκ]
                     simp
                   have hK1 : K c = 1 := by rw [← hsub c hc0]; exact hG
                   set f : ℝ → ℝ := fun σ => Real.exp (-σ) * min 1 (c / σ) * H (min σ c) with hf
                   set g1 : ℝ → ℝ := fun σ => Real.exp (-σ) * (k σ - K σ) with hg1
                   set g2 : ℝ → ℝ := fun σ => (Real.exp c - 1 - c) * (σ⁻¹ * Real.exp (-σ)) with hg2
                   have heq1 : EqOn g1 f (Ioc 0 c) := by
                     intro σ hσ
                     have h1 : min 1 (c / σ) = 1 := min_eq_left ((one_le_div hσ.1).2 hσ.2)
                     have h2 : min σ c = σ := min_eq_left hσ.2
                     simp only [hf, hg1, h1, h2, hHf σ hσ.1, hk]; ring
                   have heq2 : EqOn g2 f (Ioi c) := by
                     intro σ hσ
                     have hσ0 : 0 < σ := hc0.trans hσ
                     have h1 : min 1 (c / σ) = c / σ := min_eq_right ((div_le_one hσ0).2 hσ.le)
                     have h2 : min σ c = c := min_eq_right hσ.le
                     simp only [hf, hg2, h1, h2, hHf c hc0, hK1]
                     field_simp
                   have hg1i : IntervalIntegrable g1 volume 0 c := by
                     have : IntervalIntegrable (fun σ => k σ - K σ) volume 0 c :=
                       (hk_int 0 c).sub (hKc.intervalIntegrable 0 c)
                     exact this.continuousOn_mul (Real.continuous_exp.comp continuous_neg).continuousOn
                   have hI1 : IntegrableOn f (Ioc 0 c) :=
                     ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).1 hg1i).congr_fun heq1
                       measurableSet_Ioc
                   have hg2i : IntegrableOn g2 (Ioi c) := by
                     refine Integrable.const_mul ?_ _
                     refine Integrable.mono' ((integrableOn_exp_neg_Ioi c).const_mul c⁻¹) ?_ ?_
                     · exact (ContinuousOn.mul (continuousOn_inv₀.mono fun x hx => (hc0.trans hx).ne')
                         (by fun_prop : Continuous fun σ:ℝ => Real.exp (-σ)).continuousOn).aestronglyMeasurable
                         measurableSet_Ioi
                     · refine ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => ?_
                       have hσ0 : 0 < σ := hc0.trans hσ
                       rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
                       exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 (le_of_lt hσ)) (Real.exp_pos _).le
                   have hI2 : IntegrableOn f (Ioi c) := hg2i.congr_fun heq2 measurableSet_Ioi
                   rw [← Ioc_union_Ioi_eq_Ioi hc0.le,
                     setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2]
                   rw [← setIntegral_congr_fun measurableSet_Ioc heq1,
                     ← setIntegral_congr_fun measurableSet_Ioi heq2]
                   rw [← intervalIntegral.integral_of_le hc0.le]
                   have hF : ∫ σ in (0:ℝ)..c, g1 σ = Real.exp (-c) * K c - Real.exp (-0) * K 0 := by
                     refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc0.le
                       ((by fun_prop : Continuous fun σ:ℝ => Real.exp (-σ)).mul hKc).continuousOn
                       (fun σ hσ => ?_) hg1i
                     have := ((hasDerivAt_neg σ).exp).mul (hKd σ hσ.1.ne')
                     refine this.congr_deriv ?_
                     simp only [hg1]; ring
                   rw [hF, hK1]
                   have h3 : ∫ x in Ioi (1:ℝ), x⁻¹ * Real.exp (-c * x) =
                       ∫ σ in Ioi c, σ⁻¹ * Real.exp (-σ) := by
                     have := integral_comp_mul_left_Ioi (fun σ => σ⁻¹ * Real.exp (-σ)) 1 hc0
                     simp only [mul_one, smul_eq_mul] at this
                     have h4 : (fun x : ℝ => x⁻¹ * Real.exp (-c * x)) =
                         fun x => c * ((c * x)⁻¹ * Real.exp (-(c * x))) := by
                       funext x
                       rcases eq_or_ne x 0 with rfl | hx
                       · simp
                       · rw [mul_inv, neg_mul]; field_simp
                     rw [h4, integral_const_mul, this]; field_simp
                   simp only [hg2]
                   rw [integral_const_mul, samuelsGamma, h3]
                   simp [hK])
                have L4 : ∀ σ : ℝ, 0 < σ → Tendsto (fun p => term p ⌊σ / (1 - p)⌋₊ / (1 - p)) (𝓝[<] 1)
                    (𝓝 (Real.exp (-σ) * min 1 (c / σ) * H (min σ c))) := by
                  intro σ hσ
                  have hev2 : ∀ᶠ p in 𝓝[<] (1:ℝ), 1/2 < p ∧ p < 1 := by
                    have h1 : ∀ᶠ p in 𝓝[<] (1:ℝ), 1/2 < p :=
                      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
                    filter_upwards [h1, self_mem_nhdsWithin] with p hp hp' using ⟨hp, hp'⟩
                  have hp1 : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) :=
                    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
                  have hε : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝 0) := by
                    have := (tendsto_const_nhds (x := (1:ℝ))).sub hp1
                    simpa using this
                  have hfl : ∀ p : ℝ, p < 1 → σ < (1 - p) * ((⌊σ / (1 - p)⌋₊ : ℝ) + 1) ∧
                      (1 - p) * (⌊σ / (1 - p)⌋₊ : ℝ) ≤ σ := by
                    intro p hp
                    have he : 0 < 1 - p := by linarith
                    have h1 := Nat.lt_floor_add_one (σ / (1 - p))
                    have h2 := Nat.floor_le (div_nonneg hσ.le he.le)
                    rw [div_lt_iff₀ he] at h1
                    rw [le_div_iff₀ he] at h2
                    constructor <;> linarith
                  have hA : Tendsto (fun p : ℝ => (1 - p) * ((⌊σ / (1 - p)⌋₊ : ℝ) + 1)) (𝓝[<] 1)
                      (𝓝 σ) := by
                    have hup : Tendsto (fun p : ℝ => σ + (1 - p)) (𝓝[<] 1) (𝓝 σ) := by
                      simpa using (tendsto_const_nhds (x := σ)).add hε
                    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
                    · filter_upwards [self_mem_nhdsWithin] with p hp
                      exact (hfl p hp).1.le
                    · filter_upwards [self_mem_nhdsWithin] with p hp
                      have := (hfl p hp).2
                      linarith
                  have hB : Tendsto (fun p : ℝ => (1 - p) * (⌊σ / (1 - p)⌋₊ : ℝ)) (𝓝[<] 1) (𝓝 σ) := by
                    have := hA.sub hε
                    rw [sub_zero] at this
                    refine this.congr (fun p => ?_)
                    ring
                  have hpow : Tendsto (fun p : ℝ => p ^ ⌊σ / (1 - p)⌋₊) (𝓝[<] 1)
                      (𝓝 (Real.exp (-σ))) := by
                    have hlog : Tendsto (fun p : ℝ => (⌊σ / (1 - p)⌋₊ : ℝ) * Real.log p) (𝓝[<] 1)
                        (𝓝 (-σ)) := by
                      have hlo : Tendsto (fun p : ℝ => -((1 - p) * (⌊σ / (1 - p)⌋₊ : ℝ)) / p) (𝓝[<] 1)
                          (𝓝 (-σ)) := by
                        have := hB.neg.div hp1 one_ne_zero
                        rw [div_one] at this
                        exact this
                      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hB.neg ?_ ?_
                      · filter_upwards [hev2] with p hp
                        have hp0 : 0 < p := by linarith [hp.1]
                        have h := Real.one_sub_inv_le_log_of_pos hp0
                        have hn0 : (0:ℝ) ≤ ⌊σ / (1 - p)⌋₊ := Nat.cast_nonneg _
                        calc -((1 - p) * (⌊σ / (1 - p)⌋₊ : ℝ)) / p
                            = (⌊σ / (1 - p)⌋₊ : ℝ) * (1 - p⁻¹) := by field_simp; ring
                          _ ≤ (⌊σ / (1 - p)⌋₊ : ℝ) * Real.log p := mul_le_mul_of_nonneg_left h hn0
                      · filter_upwards [hev2] with p hp
                        have hp0 : 0 < p := by linarith [hp.1]
                        have h := Real.log_le_sub_one_of_pos hp0
                        have hn0 : (0:ℝ) ≤ ⌊σ / (1 - p)⌋₊ := Nat.cast_nonneg _
                        have := mul_le_mul_of_nonneg_left h hn0
                        show (⌊σ / (1 - p)⌋₊ : ℝ) * Real.log p ≤ -((1 - p) * (⌊σ / (1 - p)⌋₊ : ℝ))
                        linarith
                    refine ((Real.continuous_exp.tendsto _).comp hlog).congr' ?_
                    filter_upwards [hev2] with p hp
                    have hp0 : 0 < p := by linarith [hp.1]
                    simp only [Function.comp]
                    rw [Real.exp_nat_mul, Real.exp_log hp0]
                  have hratio : Tendsto (fun p : ℝ => min (1 - p) (c / ((⌊σ / (1 - p)⌋₊ : ℝ) + 1)) / (1 - p))
                      (𝓝[<] 1) (𝓝 (min 1 (c / σ))) := by
                    have h := (tendsto_const_nhds (x := (1:ℝ))).min
                      ((tendsto_const_nhds (x := c)).div hA hσ.ne')
                    refine h.congr' ?_
                    filter_upwards [self_mem_nhdsWithin] with p hp
                    have he : 0 < 1 - p := by linarith [show p < 1 from hp]
                    simp only [Pi.div_apply]
                    rw [← min_div_div_right he.le, div_self he.ne', div_div, mul_comm (1 - p)]
                  have hkap : Tendsto (fun p : ℝ => min (1 - p) (c / ((⌊σ / (1 - p)⌋₊ : ℝ) + 1)) *
                      ((⌊σ / (1 - p)⌋₊ : ℝ) + 1)) (𝓝[<] 1) (𝓝 (min σ c)) := by
                    refine (hA.min tendsto_const_nhds).congr' ?_
                    filter_upwards [self_mem_nhdsWithin] with p hp
                    have hn1 : (0:ℝ) < (⌊σ / (1 - p)⌋₊ : ℝ) + 1 := by positivity
                    rw [min_mul_of_nonneg _ _ hn1.le, div_mul_cancel₀ _ hn1.ne']
                  have hδ0 : Tendsto (fun p : ℝ => min (1 - p) (c / ((⌊σ / (1 - p)⌋₊ : ℝ) + 1)))
                      (𝓝[<] 1) (𝓝 0) := by
                    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε ?_ ?_
                    · filter_upwards [self_mem_nhdsWithin] with p hp
                      have he : 0 < 1 - p := by linarith [show p < 1 from hp]
                      exact le_min he.le (by positivity)
                    · exact Eventually.of_forall (fun p => min_le_left _ _)
                  have hJ' := L3 (fun p => min (1 - p) (c / ((⌊σ / (1 - p)⌋₊ : ℝ) + 1)))
                    (fun p => ⌊σ / (1 - p)⌋₊) (min σ c) (le_min hσ.le hc0.le) hδ0 ?_ hkap
                  · have hmain := (hpow.mul hratio).mul hJ'
                    refine hmain.congr' ?_
                    filter_upwards [hev2] with p hp
                    rw [L1 p hp.1 hp.2]
                    ring
                  · filter_upwards [hev2] with p hp
                    have he : 0 < 1 - p := by linarith [hp.2]
                    have hn1 : (0:ℝ) < (⌊σ / (1 - p)⌋₊ : ℝ) + 1 := by positivity
                    refine ⟨lt_min he (div_pos hc0 hn1), ?_, ?_⟩
                    · exact (min_le_left _ _).trans (by linarith [hp.1])
                    · rw [min_mul_of_nonneg _ _ hn1.le, div_mul_cancel₀ _ hn1.ne']
                      exact min_le_right _ _
                have L6 : ∀ p : ℝ, 1/2 < p → p < 1 → ∀ σ : ℝ, 0 < σ →
                    |term p ⌊σ / (1 - p)⌋₊ / (1 - p)| ≤ 3 * (1 + c * Real.exp (2 * c)) * Real.exp (-σ) := by
                  intro p hp1 hp2 σ hσ
                  set n := ⌊σ / (1 - p)⌋₊ with hn
                  have hε : 0 < 1 - p := by linarith
                  set δ := min (1 - p) (c / (n + 1)) with hδ
                  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
                  have hδ0 : 0 ≤ δ := le_min hε.le (by positivity)
                  have hδε : δ ≤ 1 - p := min_le_left _ _
                  have hδc : δ * (n + 1) ≤ c := by
                    have := min_le_right (1 - p) (c / (n + 1))
                    calc δ * (n + 1) ≤ c / (n + 1) * (n + 1) := by gcongr
                      _ = c := by field_simp
                  have hJb := L2 δ hδ0 (by linarith) n hδc
                  have hpn : p ^ n ≤ 3 * Real.exp (-σ) := by
                    have h1 : p ≤ Real.exp (-(1 - p)) := by linarith [Real.add_one_le_exp (-(1 - p))]
                    have h2 : p ^ n ≤ Real.exp (-(1 - p)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
                    rw [← Real.exp_nat_mul] at h2
                    have h3 : σ / (1 - p) < n + 1 := Nat.lt_floor_add_one _
                    have h4 : σ < (n + 1) * (1 - p) := by rwa [div_lt_iff₀ hε] at h3
                    have h5 : (n:ℝ) * -(1 - p) ≤ 1 + -σ := by linarith
                    calc p ^ n ≤ Real.exp (n * -(1 - p)) := h2
                      _ ≤ Real.exp (1 + -σ) := Real.exp_le_exp.2 h5
                      _ = Real.exp 1 * Real.exp (-σ) := Real.exp_add _ _
                      _ ≤ 3 * Real.exp (-σ) := by
                        gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le
                  rw [L1 p hp1 hp2 n]
                  have hB : 0 ≤ 1 + c * Real.exp (2 * c) := by positivity
                  rw [abs_div, abs_of_pos hε, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _),
                    abs_of_nonneg hδ0, div_le_iff₀ hε]
                  calc p ^ n * δ * |J δ n| ≤ (3 * Real.exp (-σ)) * (1 - p) * (1 + c * Real.exp (2 * c)) := by
                        gcongr
                    _ = _ := by ring
                have Lsum : ∀ p : ℝ, 1/2 < p → p < 1 → Summable (fun i => |term p i|) := by
                  intro p hp1 hp2
                  have hε : 0 < 1 - p := by linarith
                  refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
                    ((summable_geometric_of_lt_one (by linarith) hp2).mul_right
                      ((1 - p) * (1 + c * Real.exp (2 * c))))
                  have hn1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
                  set δ := min (1 - p) (c / (i + 1)) with hδ
                  have hδ0 : 0 ≤ δ := le_min hε.le (by positivity)
                  have hδε : δ ≤ 1 - p := min_le_left _ _
                  have hδc : δ * (i + 1) ≤ c := by
                    have := min_le_right (1 - p) (c / (i + 1))
                    calc δ * (i + 1) ≤ c / (i + 1) * (i + 1) := by gcongr
                      _ = c := by field_simp
                  have hJb := L2 δ hδ0 (by linarith) i hδc
                  rw [L1 p hp1 hp2 i, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _),
                    abs_of_nonneg hδ0, mul_assoc]
                  gcongr
                have hev : ∀ᶠ p in 𝓝[<] (1:ℝ), 1/2 < p ∧ p < 1 := by
                  have h1 : ∀ᶠ p in 𝓝[<] (1:ℝ), 1/2 < p :=
                    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
                  filter_upwards [h1, self_mem_nhdsWithin] with p hp hp' using ⟨hp, hp'⟩
                have hrep : ∀ᶠ p in 𝓝[<] (1:ℝ), eqOne p (tPrime c) =
                    ∫ σ in Ioi (0:ℝ), term p ⌊σ / (1 - p)⌋₊ / (1 - p) := by
                  filter_upwards [hev] with p hp
                  rw [heq]; exact L5 (term p) (Lsum p hp.1 hp.2) (1 - p) (by linarith [hp.2])
                rw [← L7]
                refine Tendsto.congr' (EventuallyEq.symm hrep) ?_
                refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
                  (fun σ => 3 * (1 + c * Real.exp (2 * c)) * Real.exp (-σ)) ?_ ?_ ?_ ?_
                · filter_upwards [hev] with p hp
                  exact (((measurable_from_nat (f := term p)).comp
                    (Nat.measurable_floor.comp (measurable_id.div_const _))).div_const _).aestronglyMeasurable
                · filter_upwards [hev] with p hp
                  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
                  intro σ hσ
                  rw [Real.norm_eq_abs]; exact L6 p hp.1 hp.2 σ hσ
                · exact (integrableOn_exp_neg_Ioi 0).const_mul _
                · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
                  intro σ hσ; exact L4 σ hσ
            obtain ⟨c, hc, huniq⟩ := hC
            exact ⟨c, ⟨hc, hL c hc⟩, fun y hy => huniq y hy.1⟩
