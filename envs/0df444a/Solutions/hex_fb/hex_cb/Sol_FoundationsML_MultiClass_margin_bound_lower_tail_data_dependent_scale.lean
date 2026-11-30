-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_lower_tail_data_dependent_scale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:07.474732+00:00
-- url     : https://prove2.me/submissions/506d8bd3-c17d-4227-9771-79a6b197644a

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Theorems.hex_90.hex_3a.Thm_FoundationsML_MultiClass_rademacher_bound_measurable_suprema
import Theorems.hex_4d.hex_30.Thm_FoundationsML_SVM_talagrands_lemma_v2
import Theorems.hex_40.hex_4f.Thm_FoundationsML_MultiClass_margin_cost_dyadic_scale_comparison

open MeasureTheory ProbabilityTheory Finset

namespace KPT1Aux

lemma sSup_image_range {S ι : Type} (h : (S → ℝ) → ℝ) (g : ι → S → ℝ) :
    sSup (h '' Set.range g) = ⨆ j, h (g j) := by
  rw [← Set.range_comp]; rfl

lemma abs_iSup_le {ι : Type} [Nonempty ι] (v : ι → ℝ) (C : ℝ) (hv : ∀ j, |v j| ≤ C) :
    |⨆ j, v j| ≤ C := by
  have hb : BddAbove (Set.range v) := ⟨C, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hv j)⟩
  rw [abs_le]; constructor
  · have j := Classical.arbitrary ι
    exact (neg_le.1 ((neg_le_abs (v j)).trans (hv j))).trans (le_ciSup hb j) |>.trans' le_rfl
  · exact ciSup_le fun j => (le_abs_self _).trans (hv j)

end KPT1Aux

open KPT1Aux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hup : ∀ x, φ x ≤ Set.indicator (Set.Iic (0 : ℝ)) 1 x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal <
        (⨆ d : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / d) - 8 * L / d * Rn -
          Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n))) - t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by
  classical
  intro Rn
  obtain ⟨B, hB⟩ := hFb
  set μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n => P with hμ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let Lk : ℕ → ℝ := fun k => L * 2 ^ (k + 1)
  have hLk : ∀ k, 0 ≤ Lk k := fun k => by positivity
  let ψ0 : ℝ → ℝ := fun x => max (φ x) 0
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => (hup x).trans (by
    by_cases hx : x ∈ Set.Iic (0 : ℝ) <;> simp [hx])
  have hψ0_01 : ∀ x, ψ0 x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_right _ _, max_le (hφ1 x) zero_le_one⟩
  have hψ0_up : ∀ x, ψ0 x ≤ Set.indicator (Set.Iic (0 : ℝ)) 1 x := fun x =>
    max_le (hup x) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hψ0a : Antitone ψ0 := fun a b h => max_le_max (hφa h) le_rfl
  have hψ0lip : ∀ x y, |ψ0 x - ψ0 y| ≤ L * |x - y| := by
    intro x y
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    exact max_le (hlip x y) (mul_nonneg hL (abs_nonneg _))
  have hψ0m : Measurable ψ0 := by
    have : LipschitzWith L.toNNReal φ := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]; exact hlip x y
    exact this.continuous.measurable.max measurable_const
  have hdiv : ∀ (k : ℕ) (x : ℝ), x / (2⁻¹ : ℝ) ^ (k + 1) = x * 2 ^ (k + 1) := fun k x => by
    rw [inv_pow, div_inv_eq_mul]
  let ψ : ℕ → ℝ → ℝ := fun k x => 1 - ψ0 (x / (2⁻¹ : ℝ) ^ (k + 1))
  have hψ01 : ∀ k x, ψ k x ∈ Set.Icc (0 : ℝ) 1 := fun k x =>
    ⟨by simp only [ψ]; linarith [(hψ0_01 (x / (2⁻¹ : ℝ) ^ (k + 1))).2],
     by simp only [ψ]; linarith [(hψ0_01 (x / (2⁻¹ : ℝ) ^ (k + 1))).1]⟩
  have hψlip : ∀ k x y, |ψ k x - ψ k y| ≤ Lk k * |x - y| := by
    intro k x y
    rw [show ψ k x - ψ k y = -(ψ0 (x / (2⁻¹ : ℝ) ^ (k + 1)) - ψ0 (y / (2⁻¹ : ℝ) ^ (k + 1))) by
      simp only [ψ]; ring, abs_neg]
    refine (hψ0lip _ _).trans (le_of_eq ?_)
    rw [hdiv, hdiv, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]
    simp only [Lk]; ring
  have hψm : ∀ k, Measurable (ψ k) := fun k =>
    measurable_const.sub (hψ0m.comp (measurable_id.div_const _))
  -- Rademacher average with absolute values
  let Aabs : (Fin n → S) → ℝ := fun X => (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
  have hsgnB : ∀ (σ : Fin n → Bool) (v : Fin n → ℝ) (C : ℝ), (∀ i, |v i| ≤ C) →
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * v i| ≤ C := by
    intro σ v C hv
    rw [abs_mul, abs_of_pos (one_div_pos.2 hn')]
    calc 1 / (n : ℝ) * |∑ i, (if σ i then (1 : ℝ) else -1) * v i|
        ≤ 1 / (n : ℝ) * ∑ _i : Fin n, C := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ => ?_)) (by positivity)
          rw [abs_mul]; split_ifs <;> simp [hv i]
      _ = C := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hAabs_m : Measurable Aabs := by
    refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)
    refine Measurable.iSup fun j => ?_
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).abs
    exact measurable_const.mul ((hFm j).comp (measurable_pi_apply i))
  have hAabs_nonneg : ∀ X, 0 ≤ Aabs X := fun X =>
    mul_nonneg (by positivity) (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  have hAabs_le : ∀ X, |Aabs X| ≤ B := by
    intro X
    rw [abs_of_nonneg (hAabs_nonneg X)]
    calc Aabs X ≤ (2 ^ n : ℝ)⁻¹ * ∑ _σ : Fin n → Bool, B := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ?_) (by positivity)
          refine (le_abs_self _).trans (abs_iSup_le _ B fun j => ?_)
          rw [abs_abs]; exact hsgnB σ _ B fun i => hB j (X i)
      _ = B := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; field_simp
  have hAabs_int : Integrable Aabs μ :=
    Integrable.of_bound hAabs_m.aestronglyMeasurable B (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs]; exact hAabs_le X)
  have hRn : Rn = ∫ X, Aabs X ∂μ := rfl
  have hRn0 : 0 ≤ Rn := integral_nonneg hAabs_nonneg
  -- per-scale objects
  let G : ℕ → Set (S → ℝ) := fun k => Set.range fun j : ι => fun x => ψ k (F j x)
  let δ : ℕ → ℝ := fun k => Real.exp (-2 * (t + Real.sqrt (Real.log (k + 1))) ^ 2)
  have hloga : ∀ k : ℕ, 0 ≤ Real.log ((k : ℝ) + 1) :=
    fun k => Real.log_nonneg (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have hδ0 : ∀ k, 0 < δ k := fun k => Real.exp_pos _
  have hδ1 : ∀ k, δ k < 1 := by
    intro k
    have : 0 < t + Real.sqrt (Real.log (k + 1)) := by positivity
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
  have hsq : ∀ k : ℕ, Real.sqrt (Real.log (1 / δ k) / (2 * n)) =
      t / Real.sqrt n + Real.sqrt (Real.log (k + 1) / n) := by
    intro k
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    rw [one_div, Real.log_inv, Real.log_exp, Real.sqrt_div' _ hn'.le]
    rw [show -(-2 * (t + Real.sqrt (Real.log (k + 1))) ^ 2) / (2 * n) =
        ((t + Real.sqrt (Real.log (k + 1))) / Real.sqrt n) ^ 2 by
      rw [div_pow, Real.sq_sqrt hn'.le]; field_simp]
    rw [Real.sqrt_sq (by positivity)]; ring
  -- measurability of the Good events, and the probability bound
  let Good : ℕ → Set (Fin n → S) := fun k =>
    {X | ∀ g ∈ G k, (∫ z, g z ∂P) ≤ (1 / (n : ℝ)) * ∑ i, g (X i) +
        2 * FoundationsML.MultiClass.RademacherComplexity P (G k) n +
        Real.sqrt (Real.log (1 / δ k) / (2 * n))}
  have hGm : ∀ k, ∀ g ∈ G k, Measurable g := by
    rintro k _ ⟨j, rfl⟩; exact (hψm k).comp (hFm j)
  have hGb : ∀ k, ∀ g ∈ G k, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro k _ ⟨j, rfl⟩ z; exact hψ01 k _
  have hGood_meas : ∀ k, MeasurableSet (Good k) := by
    intro k
    have : Good k = ⋂ j : ι, {X : Fin n → S | (∫ z, ψ k (F j z) ∂P) ≤
        (1 / (n : ℝ)) * ∑ i, ψ k (F j (X i)) +
        2 * FoundationsML.MultiClass.RademacherComplexity P (G k) n +
        Real.sqrt (Real.log (1 / δ k) / (2 * n))} := by
      ext X; simp only [Good, G, Set.forall_mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_
    refine ((measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).add_const _).add_const _
    exact (hψm k).comp ((hFm j).comp (measurable_pi_apply i))
  have hGood_prob : ∀ k, 1 - δ k ≤ (μ (Good k)).toReal := by
    intro k
    refine FoundationsML.MultiClass.rademacher_bound_measurable_suprema P (G k) (hGb k) (hGm k) n hn
      ?_ ?_ ?_ (δ k) (hδ0 k) (hδ1 k)
    · simp only [G, sSup_image_range]
      refine Measurable.iSup fun j => measurable_const.sub (measurable_const.mul
        (Finset.measurable_sum _ fun i _ => ?_))
      exact (hψm k).comp ((hFm j).comp (measurable_pi_apply i))
    · simp only [G, sSup_image_range]
      refine Measurable.iSup fun j => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact ((hψm k).comp ((hFm j).comp ((measurable_pi_apply i).comp measurable_snd))).sub
        ((hψm k).comp ((hFm j).comp ((measurable_pi_apply i).comp measurable_fst)))
    · intro σ
      simp only [G, sSup_image_range]
      refine Measurable.iSup fun j => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact measurable_const.mul ((hψm k).comp ((hFm j).comp (measurable_pi_apply i)))
  have hcompl : ∀ k, μ (Good k)ᶜ ≤ ENNReal.ofReal (δ k) := by
    intro k
    rw [prob_compl_eq_one_sub (hGood_meas k), tsub_le_iff_right]
    have hfin : μ (Good k) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add (hδ0 k).le ENNReal.toReal_nonneg]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hGood_prob k])
  -- Rademacher complexity of the composed class
  have hRC : ∀ k, FoundationsML.MultiClass.RademacherComplexity P (G k) n ≤ Lk k * Rn := by
    intro k
    have hpt : ∀ X : Fin n → S, FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X ≤
        Lk k * Aabs X := by
      intro X
      have hT := FoundationsML.SVM.talagrands_lemma_v2 (Set.range F) ⟨-B, B, by
          rintro _ ⟨j, rfl⟩ x; exact abs_le.1 (hB j x)⟩ X (fun _ => ψ k) (Lk k) (hLk k)
        (fun _ => hψlip k)
      have e1 : FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X =
          (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
            sSup ((fun h : S → ℝ => (1 / (n : ℝ)) * ∑ i : Fin n,
              (if σ i then (1 : ℝ) else -1) * ψ k (h (X i))) '' Set.range F) := by
        simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
      have e2 : FoundationsML.SVM.EmpiricalRademacherComplexity (Set.range F) X ≤ Aabs X := by
        simp only [FoundationsML.SVM.EmpiricalRademacherComplexity, sSup_image_range, Aabs]
        rw [one_div ((2 : ℝ) ^ n)]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ?_) (by positivity)
        refine ciSup_mono ⟨B, ?_⟩ fun j => le_abs_self _
        rintro _ ⟨j, rfl⟩; exact hsgnB σ _ B fun i => hB j (X i)
      rw [e1]; exact hT.trans (mul_le_mul_of_nonneg_left (by simpa [one_div] using e2) (hLk k))
    have hEm : Measurable fun X : Fin n → S =>
        FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X := by
      simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
      refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)
      refine Measurable.iSup fun j => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact measurable_const.mul ((hψm k).comp ((hFm j).comp (measurable_pi_apply i)))
    have hEb : ∀ X : Fin n → S,
        |FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X| ≤ 1 := by
      intro X
      simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 1 / (2 : ℝ) ^ n * |∑ σ : Fin n → Bool, ⨆ j, 1 / (n : ℝ) * ∑ i : Fin n,
            (if σ i then (1 : ℝ) else -1) * ψ k (F j (X i))|
          ≤ 1 / (2 : ℝ) ^ n * ∑ _σ : Fin n → Bool, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun σ _ => abs_iSup_le _ 1 fun j => hsgnB σ _ 1 fun i => ?_))
              (by positivity)
            rw [abs_of_nonneg (hψ01 k _).1]; exact (hψ01 k _).2
        _ = 1 := by
            simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; field_simp
    have hEint : Integrable (fun X : Fin n → S =>
        FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X) μ :=
      Integrable.of_bound hEm.aestronglyMeasurable 1 (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs]; exact hEb X)
    simp only [FoundationsML.MultiClass.RademacherComplexity]
    rw [hRn, ← integral_const_mul]
    exact integral_mono hEint (hAabs_int.const_mul _) hpt
  -- inclusion of the bad event in the union of complements
  have hsub : {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal <
        (⨆ d : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / d) - 8 * L / d * Rn -
          Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n))) - t / Real.sqrt n} ⊆ ⋃ k, (Good k)ᶜ := by
    rintro X ⟨j, hj⟩
    have hbdd : BddAbove (Set.range fun d : Set.Ioc (0 : ℝ) 1 =>
        (1 / (n : ℝ)) * ∑ i, φ (F j (X i) / d) - 8 * L / d * Rn -
          Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n)) := by
      refine ⟨1, ?_⟩; rintro _ ⟨d, rfl⟩
      have h1 : (1 / (n : ℝ)) * ∑ i, φ (F j (X i) / d) ≤ 1 := by
        calc (1 / (n : ℝ)) * ∑ i, φ (F j (X i) / d) ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hφ1 _) (by positivity)
          _ = 1 := by
              simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp
      have h2 : 0 ≤ 8 * L / d * Rn := mul_nonneg (div_nonneg (by positivity) d.2.1.le) hRn0
      have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / (d : ℝ))) / n)
      linarith
    obtain ⟨d, hd⟩ := exists_lt_of_lt_ciSup
      (show (P {x | F j x ≤ 0}).toReal + t / Real.sqrt n < _ by linarith)
    have hd0 : 0 < (d : ℝ) := d.2.1
    have hd1 : (d : ℝ) ≤ 1 := d.2.2
    obtain ⟨k, hk1, hkd, hdk, -⟩ := FoundationsML.MultiClass.margin_cost_dyadic_scale_comparison hn
      0 0 le_rfl le_rfl (fun _ => (1 : ℝ)) antitone_const (fun _ _ => rfl) (fun i => F j (X i))
      d hd0 hd1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine Set.mem_iUnion.2 ⟨k', fun hG => ?_⟩
    have hg := hG (fun x => ψ k' (F j x)) ⟨j, rfl⟩
    rw [hsq k'] at hg
    have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k' + 1) := by positivity
    have hint0 : Integrable (fun z => ψ0 (F j z / (2⁻¹ : ℝ) ^ (k' + 1))) P :=
      Integrable.of_bound (hψ0m.comp ((hFm j).div_const _)).aestronglyMeasurable 1
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ0_01 _).1]; exact (hψ0_01 _).2)
    have hI : ∫ z, ψ k' (F j z) ∂P = 1 - ∫ z, ψ0 (F j z / (2⁻¹ : ℝ) ^ (k' + 1)) ∂P := by
      simp only [ψ]
      rw [integral_sub (integrable_const 1) hint0]; simp
    have hS : (1 / (n : ℝ)) * ∑ i, ψ k' (F j (X i)) =
        1 - (1 / (n : ℝ)) * ∑ i, ψ0 (F j (X i) / (2⁻¹ : ℝ) ^ (k' + 1)) := by
      simp only [ψ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    rw [hI, hS] at hg
    have hPge : ∫ z, ψ0 (F j z / (2⁻¹ : ℝ) ^ (k' + 1)) ∂P ≤ (P {x | F j x ≤ 0}).toReal := by
      have hms : MeasurableSet {x | F j x ≤ 0} := measurableSet_le (hFm j) measurable_const
      have hval : (P {x | F j x ≤ 0}).toReal = ∫ z, Set.indicator {x | F j x ≤ 0} (1 : S → ℝ) z ∂P := by
        rw [integral_indicator_one hms, measureReal_def]
      rw [hval]
      refine integral_mono hint0 ((integrable_const (1 : ℝ)).indicator hms) fun z => ?_
      by_cases hz : F j z ≤ 0
      · rw [Set.indicator_of_mem (show z ∈ {x | F j x ≤ 0} from hz)]; exact (hψ0_01 _).2
      · rw [Set.indicator_of_notMem (show z ∉ {x | F j x ≤ 0} from hz)]
        have h := hψ0_up (F j z / (2⁻¹ : ℝ) ^ (k' + 1))
        rwa [Set.indicator_of_notMem (show F j z / (2⁻¹ : ℝ) ^ (k' + 1) ∉ Set.Iic (0 : ℝ) by
          simp only [Set.mem_Iic, not_le]; push Not at hz; positivity)] at h
    have hpt : ∀ i, ψ0 (F j (X i) / d) ≤ ψ0 (F j (X i) / (2⁻¹ : ℝ) ^ (k' + 1)) := by
      intro i
      by_cases hf : F j (X i) ≤ 0
      · refine hψ0a ?_
        rw [div_le_div_iff₀ hc hd0]; nlinarith
      · push Not at hf
        have h0 : ψ0 (F j (X i) / d) = 0 := le_antisymm ((hψ0_up _).trans (by
          rw [Set.indicator_of_notMem (show F j (X i) / d ∉ Set.Iic (0 : ℝ) by
            simp only [Set.mem_Iic, not_le]; positivity)])) (hψ0_01 _).1
        rw [h0]; exact (hψ0_01 _).1
    have hPn : (1 / (n : ℝ)) * ∑ i, φ (F j (X i) / d) ≤
        (1 / (n : ℝ)) * ∑ i, ψ0 (F j (X i) / (2⁻¹ : ℝ) ^ (k' + 1)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (le_max_left _ _).trans (hpt i))
        (by positivity)
    have h2k : (2 : ℝ) ^ (k' + 1) ≤ 2 / d := by
      rw [le_div_iff₀ hd0]
      have e : (2 : ℝ) ^ (k' + 1) * (2⁻¹ : ℝ) ^ (k' + 1) = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith
    have hRk : 2 * FoundationsML.MultiClass.RademacherComplexity P (G k') n ≤ 8 * L / d * Rn := by
      have h1 := hRC k'
      have h3 : Lk k' * Rn ≤ 2 * L / d * Rn := by
        simp only [Lk]
        have := mul_le_mul_of_nonneg_left h2k hL
        have e : L * (2 / d) = 2 * L / d := by ring
        rw [e] at this
        exact mul_le_mul_of_nonneg_right this hRn0
      have h4 : 0 ≤ 2 * L / d * Rn := mul_nonneg (div_nonneg (by positivity) hd0.le) hRn0
      have e8 : 8 * L / d * Rn = 4 * (2 * L / d * Rn) := by ring
      rw [e8]; linarith
    have hk_le : (k' : ℝ) + 1 ≤ Real.logb 2 (2 / d) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
        show ((k' : ℝ) + 1) = ((k' + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact h2k
    have hlogk : Real.sqrt (Real.log ((k' : ℝ) + 1) / n) ≤
        Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) hk_le) hn'.le)
    linarith
  -- summation
  have hsum : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  have hδle : ∀ k : ℕ, δ k ≤ Real.exp (-2 * t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have ha := hloga k
    have hsa := Real.sq_sqrt ha
    have hst := Real.sqrt_nonneg (Real.log (k + 1))
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    calc δ k ≤ Real.exp (-2 * t ^ 2 + -2 * Real.log (k + 1)) :=
          Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht.le hst])
      _ = Real.exp (-2 * t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
          rw [Real.exp_add, show -2 * Real.log ((k : ℝ) + 1) = -(Real.log (k + 1) + Real.log (k + 1))
            by ring, Real.exp_neg, Real.exp_add, Real.exp_log hk1]; ring
  calc μ {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal <
        (⨆ d : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / d) - 8 * L / d * Rn -
          Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n))) - t / Real.sqrt n}
      ≤ μ (⋃ k, (Good k)ᶜ) := measure_mono hsub
    _ ≤ ∑' k, μ (Good k)ᶜ := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-2 * t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) :=
        ENNReal.tsum_le_tsum fun k => (hcompl k).trans (ENNReal.ofReal_le_ofReal (hδle k))
    _ = ENNReal.ofReal (Real.exp (-2 * t ^ 2) * (Real.pi ^ 2 / 6)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.mul_left _).summable,
          (hsum.mul_left _).tsum_eq]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hp := Real.pi_lt_d2
        have hp0 := Real.pi_pos
        have he := Real.exp_pos (-2 * t ^ 2)
        have h2 : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_left h2 he.le]
