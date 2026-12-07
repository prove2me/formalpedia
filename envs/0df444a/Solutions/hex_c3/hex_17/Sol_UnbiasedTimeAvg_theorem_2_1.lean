-- Prove2me | solution 1 for UnbiasedTimeAvg.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T17:43:10.708685+00:00
-- url     : https://prove2.me/submissions/6b044dee-a54e-483d-95a5-9ac7cc78a999

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Theorems.hex_83.hex_15.Thm_UnbiasedTimeAvg_proposition_B_1
import Theorems.hex_86.hex_0d.Thm_UnbiasedTimeAvg_lemma_2_1
import Theorems.hex_4d.hex_29.Thm_UnbiasedTimeAvg_proposition_C_1

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma nuBar_le_nuBar_zero {ν : ℕ → ℝ} (hν : A1Sequence ν) (j : ℕ) :
    nuBar ν j ≤ nuBar ν 0 := by
  unfold nuBar
  have hsumm0 : Summable (fun i : ℕ => Real.sqrt (ν (i + 0) / (((i + 0 : ℕ) : ℝ) + 1))) := by
    simpa using hν.summable_sqrt
  have hsummj : Summable (fun i : ℕ => Real.sqrt (ν (i + j) / (((i + j : ℕ) : ℝ) + 1))) := by
    have h := (summable_nat_add_iff j).mpr hν.summable_sqrt
    simpa using h
  refine Summable.tsum_le_tsum_of_inj (fun i => i + j) (fun _ _ h => Nat.add_right_cancel h)
    (fun _ _ => Real.sqrt_nonneg _) (fun i => by simp) hsummj hsumm0

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, (X ω) ^ 2 ∂P := by
  set c : ℝ := ∫ ω, X ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (X ω - c) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hint_sq : Integrable (fun ω => (X ω) ^ 2) P := hX.integrable_sq
  have hint_X : Integrable X P := hX.integrable one_le_two
  have hexp : ∫ ω, (X ω - c) ^ 2 ∂P = (∫ ω, (X ω) ^ 2 ∂P) - c ^ 2 := by
    have hpt : (fun ω => (X ω - c) ^ 2) =
        fun ω => ((X ω) ^ 2 - (2 * c) * X ω) + c ^ 2 := by
      funext ω; ring
    have hint1 : Integrable (fun ω => (X ω) ^ 2 - (2 * c) * X ω) P :=
      hint_sq.sub (hint_X.const_mul _)
    rw [hpt, integral_add hint1 (integrable_const _),
      integral_sub hint_sq (hint_X.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  linarith

private lemma integral_sub_sq_eq_variance_add_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : MemLp V 2 P) (μ : ℝ) :
    ∫ ω, (V ω - μ) ^ 2 ∂P = variance V P + (∫ ω, V ω ∂P - μ) ^ 2 := by
  set m : ℝ := ∫ ω, V ω ∂P
  have hVc : MemLp (fun ω => V ω - m) 2 P := hV.sub (memLp_const m)
  have hint_Vc : Integrable (fun ω => V ω - m) P := hVc.integrable one_le_two
  have hint_Vc2 : Integrable (fun ω => (V ω - m) ^ 2) P := hVc.integrable_sq
  have hzero : ∫ ω, (V ω - m) ∂P = 0 := by
    rw [integral_sub (hV.integrable one_le_two) (integrable_const m), integral_const,
      probReal_univ, one_smul]
    ring
  have hvar : variance V P = ∫ ω, (V ω - m) ^ 2 ∂P :=
    variance_eq_integral hV.aemeasurable
  have hpt : (fun ω => (V ω - μ) ^ 2) =
      fun ω => ((V ω - m) ^ 2 + (2 * (m - μ)) * (V ω - m)) + (m - μ) ^ 2 := by
    funext ω; ring
  have hint1 : Integrable (fun ω => (V ω - m) ^ 2 + (2 * (m - μ)) * (V ω - m)) P :=
    hint_Vc2.add (hint_Vc.const_mul _)
  rw [hpt, integral_add hint1 (integrable_const _),
    integral_add hint_Vc2 (hint_Vc.const_mul _), integral_const_mul, hzero, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul, hvar]

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν) :
    ∃ μ : ℝ, Tendsto (fun h : ℕ => ∫ ω, f (coupledChain g x₀ U h 0 ω) ∂P) atTop (𝓝 μ) ∧
      (∀ h : ℕ, |∫ ω, f (coupledChain g x₀ U h 0 ω) ∂P - μ| ≤ Real.sqrt (ν h)) ∧
      (∀ h k : ℕ, 0 < k →
        |∫ ω, (1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), f (coupledChain g x₀ U i 0 ω) ∂P - μ|
          ≤ nuBar ν (h / 2) / Real.sqrt k) ∧
      (∀ h k : ℕ, 0 < k →
        ∫ ω, ((1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), f (coupledChain g x₀ U i 0 ω) - μ) ^ 2 ∂P
          ≤ 26 * (nuBar ν 0) ^ 2 / k) := by
  -- Step 1: ν is summable, hence ν(i) → 0 and √ν(i) → 0
  have hν_summ : Summable ν := by
    refine summable_of_sum_range_le (fun i => le_of_lt (hA1.seq.pos i)) (c := (nuBar ν 0) ^ 2) fun n => ?_
    cases n with
    | zero => simp [sq_nonneg]
    | succ n =>
      have hC1 := proposition_C_1 hA1.seq 0 n (by omega)
      have hset : Finset.range (n + 1) = Finset.Icc (2 * 0) n := by
        ext i; simp
      rw [hset]
      exact hC1
  have hν_zero : Tendsto ν atTop (𝓝 0) := hν_summ.tendsto_atTop_zero
  have hsqrt_zero : Tendsto (fun i => Real.sqrt (ν i)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hν_zero
    simpa [Real.sqrt_zero, Function.comp_def] using h
  -- Step 2: IdentDistrib of coupledChain i m and coupledChain (i + m) 0
  have hident_im : ∀ i m : ℕ,
      IdentDistrib (fun ω => f (coupledChain g x₀ U i m ω))
        (fun ω => f (coupledChain g x₀ U (i + m : ℕ) 0 ω)) P P := fun i m => by
    have hB1 := (proposition_B_1 hM (i : ℤ) (m : ℤ) 0 (by omega) (by omega)).1
    have hcomp := hB1.comp (hM.measurable_f.comp measurable_fst)
    simpa [Function.comp_def, Nat.cast_add] using hcomp
  -- Step 3: |E[f(X_{i+m})] - E[f(X_i)]| ≤ √ν(i)
  let a : ℕ → ℝ := fun h => ∫ ω, f (coupledChain g x₀ U h 0 ω) ∂P
  have hdiff_bound : ∀ i m : ℕ, |a (i + m) - a i| ≤ Real.sqrt (ν i) := fun i m => by
    have hmem_im : MemLp (fun ω => f (coupledChain g x₀ U i m ω)) 2 P :=
      (hident_im i m).memLp_iff.mpr (hM.memLp_f (i + m))
    have hmem_diff : MemLp (fun ω => f (coupledChain g x₀ U i m ω) - f (coupledChain g x₀ U i 0 ω)) 2 P :=
      hmem_im.sub (hM.memLp_f i)
    have hsq_le : ∫ ω, (f (coupledChain g x₀ U i m ω) - f (coupledChain g x₀ U i 0 ω)) ^ 2 ∂P ≤ ν i := by
      have hcoup := hA1.coupling i m
      rw [← ofReal_integral_eq_lintegral_ofReal hmem_diff.integrable_sq
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hcoup
      exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt (hA1.seq.pos i))).mp hcoup
    have hsq_mean : (∫ ω, (f (coupledChain g x₀ U i m ω) - f (coupledChain g x₀ U i 0 ω)) ∂P) ^ 2 ≤ ν i :=
      (sq_integral_le_integral_sq hmem_diff).trans hsq_le
    have hmean_eq : ∫ ω, (f (coupledChain g x₀ U i m ω) - f (coupledChain g x₀ U i 0 ω)) ∂P =
        a (i + m) - a i := by
      rw [integral_sub (hmem_im.integrable one_le_two) ((hM.memLp_f i).integrable one_le_two),
        (hident_im i m).integral_eq]
    rw [hmean_eq] at hsq_mean
    calc |a (i + m) - a i| = Real.sqrt ((a (i + m) - a i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (ν i) := Real.sqrt_le_sqrt hsq_mean
  -- Step 4: a is Cauchy, so it converges to some μ
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    rw [Metric.tendsto_atTop] at hsqrt_zero
    obtain ⟨N, hN⟩ := hsqrt_zero ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hle : |a n - a N| ≤ Real.sqrt (ν N) := by
      have := hdiff_bound N (n - N)
      rwa [Nat.add_sub_of_le hn] at this
    have hlt : Real.sqrt (ν N) < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
      exact h
    exact lt_of_le_of_lt hle hlt
  obtain ⟨μ, hμ⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Step 5: (2.10) |a h - μ| ≤ √ν(h)
  have h210 : ∀ h : ℕ, |a h - μ| ≤ Real.sqrt (ν h) := fun h => by
    have htend : Tendsto (fun m : ℕ => |a (h + m) - a h|) atTop (𝓝 |μ - a h|) := by
      have h1 : Tendsto (fun m : ℕ => a (h + m)) atTop (𝓝 μ) := by
        have := hμ.comp (tendsto_add_atTop_nat h)
        simpa [Function.comp_def, add_comm] using this
      exact (h1.sub_const (a h)).abs
    have hle : |μ - a h| ≤ Real.sqrt (ν h) :=
      le_of_tendsto htend (Filter.Eventually.of_forall fun m => hdiff_bound h m)
    rwa [abs_sub_comm] at hle
  -- Step 6: (2.11) |E[(1/k) ∑ f(X_i)] - μ| ≤ nuBar ν (h / 2) / √k
  have h211 : ∀ h k : ℕ, 0 < k →
      |∫ ω, (1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), f (coupledChain g x₀ U i 0 ω) ∂P - μ|
        ≤ nuBar ν (h / 2) / Real.sqrt k := fun h k hk => by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hint_sum : ∫ ω, (1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), f (coupledChain g x₀ U i 0 ω) ∂P =
        (1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), a i := by
      rw [integral_const_mul, integral_finsetSum]
      intro i _
      exact (hM.memLp_f i).integrable one_le_two
    rw [hint_sum]
    have hcard : (Finset.Ico h (h + k)).card = k := by simp
    have hdiff_eq : (1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), a i - μ =
        (1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), (a i - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp
    rw [hdiff_eq]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico h (h + k)) (f := fun i => a i - μ)
    rw [hcard] at hcs
    have hsum_le_nu : ∑ i ∈ Finset.Ico h (h + k), (a i - μ) ^ 2 ≤ ∑ i ∈ Finset.Ico h (h + k), ν i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := h210 i
      have hsq := mul_self_le_mul_self (abs_nonneg _) hi
      rw [Real.mul_self_sqrt (le_of_lt (hA1.seq.pos i))] at hsq
      simpa [sq, sq_abs] using hsq
    have hsub_le_Icc : ∑ i ∈ Finset.Ico h (h + k), ν i ≤
        ∑ i ∈ Finset.Icc (2 * (h / 2)) (h + k - 1), ν i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => le_of_lt (hA1.seq.pos i))
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_Icc]
      omega
    have hC1 := proposition_C_1 hA1.seq (h / 2) (h + k - 1) (by omega)
    have hsq_bound : ((1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), (a i - μ)) ^ 2 ≤
        (nuBar ν (h / 2) / Real.sqrt k) ^ 2 := by
      have h1 : ((1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), (a i - μ)) ^ 2 =
          (1 / (k : ℝ) ^ 2) * (∑ i ∈ Finset.Ico h (h + k), (a i - μ)) ^ 2 := by ring
      have h2 : (nuBar ν (h / 2) / Real.sqrt k) ^ 2 = (nuBar ν (h / 2)) ^ 2 / k := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hk_pos)]
      rw [h1, h2]
      have hchain : (∑ i ∈ Finset.Ico h (h + k), (a i - μ)) ^ 2 ≤
          (k : ℝ) * (nuBar ν (h / 2)) ^ 2 := by
        calc (∑ i ∈ Finset.Ico h (h + k), (a i - μ)) ^ 2
            ≤ (k : ℝ) * ∑ i ∈ Finset.Ico h (h + k), (a i - μ) ^ 2 := hcs
          _ ≤ (k : ℝ) * (nuBar ν (h / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left (hsum_le_nu.trans (hsub_le_Icc.trans hC1)) (le_of_lt hk_pos)
      calc (1 / (k : ℝ) ^ 2) * (∑ i ∈ Finset.Ico h (h + k), (a i - μ)) ^ 2
          ≤ (1 / (k : ℝ) ^ 2) * ((k : ℝ) * (nuBar ν (h / 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left hchain (by positivity)
        _ = (nuBar ν (h / 2)) ^ 2 / k := by field_simp
    have hrhs_nonneg : 0 ≤ nuBar ν (h / 2) / Real.sqrt k :=
      div_nonneg (tsum_nonneg fun _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc |(1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), (a i - μ)|
        = Real.sqrt (((1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), (a i - μ)) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((nuBar ν (h / 2) / Real.sqrt k) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = nuBar ν (h / 2) / Real.sqrt k := Real.sqrt_sq hrhs_nonneg
  -- Step 7: (2.12) MSE ≤ 26 (nuBar ν 0)^2 / k
  have h212 : ∀ h k : ℕ, 0 < k →
      ∫ ω, ((1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), f (coupledChain g x₀ U i 0 ω) - μ) ^ 2 ∂P
        ≤ 26 * (nuBar ν 0) ^ 2 / k := fun h k hk => by
    let V : Ω → ℝ := fun ω =>
      (1 / (k : ℝ)) * ∑ i ∈ Finset.Ico h (h + k), f (coupledChain g x₀ U i 0 ω)
    have hV_memLp : MemLp V 2 P := by
      have hsum : MemLp (fun ω => ∑ i ∈ Finset.Ico h (h + k), f (coupledChain g x₀ U i 0 ω)) 2 P := by
        simpa [Finset.sum_apply] using memLp_finsetSum (Finset.Ico h (h + k)) fun i _ => hM.memLp_f i
      exact hsum.const_mul _
    rw [integral_sub_sq_eq_variance_add_sq hV_memLp μ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hvar_bound : variance V P ≤ 25 * (nuBar ν 0) ^ 2 / k := by
      have h21 := lemma_2_1 hM hA1 h k hk
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h21
      rw [Real.mul_self_sqrt (variance_nonneg _ _)] at hsq
      have hrhs : (5 * nuBar ν 0 / Real.sqrt k) * (5 * nuBar ν 0 / Real.sqrt k) =
          25 * (nuBar ν 0) ^ 2 / k := by
        have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (le_of_lt hk_pos)
        field_simp
        nlinarith [hsk]
      linarith
    have hbias_bound : (∫ ω, V ω ∂P - μ) ^ 2 ≤ (nuBar ν 0) ^ 2 / k := by
      have hb1 := h211 h k hk
      have hnu_le := nuBar_le_nuBar_zero hA1.seq (h / 2)
      have hb2 : |∫ ω, V ω ∂P - μ| ≤ nuBar ν 0 / Real.sqrt k :=
        hb1.trans (div_le_div_of_nonneg_right hnu_le (Real.sqrt_nonneg _))
      have hsq := mul_self_le_mul_self (abs_nonneg _) hb2
      have hlhs : |∫ ω, V ω ∂P - μ| * |∫ ω, V ω ∂P - μ| = (∫ ω, V ω ∂P - μ) ^ 2 := by
        rw [← sq, sq_abs]
      have hrhs : (nuBar ν 0 / Real.sqrt k) * (nuBar ν 0 / Real.sqrt k) = (nuBar ν 0) ^ 2 / k := by
        have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (le_of_lt hk_pos)
        field_simp
        nlinarith [hsk]
      linarith
    have h26 : 25 * (nuBar ν 0) ^ 2 / (k : ℝ) + (nuBar ν 0) ^ 2 / (k : ℝ) =
        26 * (nuBar ν 0) ^ 2 / (k : ℝ) := by ring
    linarith
  exact ⟨μ, hμ, h210, h211, h212⟩
