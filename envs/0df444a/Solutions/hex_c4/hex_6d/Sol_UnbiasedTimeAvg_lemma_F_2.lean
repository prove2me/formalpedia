-- Prove2me | solution 1 for UnbiasedTimeAvg.lemma_F_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T18:04:34.476762+00:00
-- url     : https://prove2.me/submissions/bc3095df-65cc-44e6-9dad-b89acf55b82b

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_7e.hex_54.Def_UnbiasedTimeAvg_levelEstimator
import Definitions.hex_12.hex_65.Def_UnbiasedTimeAvg_increment
import Definitions.hex_66.hex_82.Def_UnbiasedTimeAvg_nuKL
import Theorems.hex_83.hex_15.Thm_UnbiasedTimeAvg_proposition_B_1

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma memLp_f_coupledChain
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) (i m : ℕ) :
    MemLp (fun ω => f (coupledChain g x₀ U i m ω)) 2 P := by
  have hB := (proposition_B_1 hM (i : ℤ) (m : ℤ) (m : ℤ) (by omega) (by omega)).1
  have hId : IdentDistrib (fun ω => f (coupledChain g x₀ U (i : ℤ) (m : ℤ) ω))
      (fun ω => f (coupledChain g x₀ U ((i : ℤ) + (m : ℤ)) 0 ω)) P P :=
    hB.comp (hM.measurable_f.comp measurable_fst)
  have hcast : ((i : ℤ) + (m : ℤ)) = ((i + m : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at hId
  exact (hId.memLp_iff (p := 2)).mpr (hM.memLp_f (i + m))

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν)
    (b' k : ℕ) (hk : 1 ≤ k) (hb' : 2 * b' ≤ k) (l : ℕ) :
    ∫ ω, (increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
        levelEstimator g x₀ U f b' k 0 ω) l ω) ^ 2 ∂P ≤ nuKL ν b' k l := by
  set m : ℕ := k * (2 ^ l - 1) with hm_def
  set m' : ℕ := k * (2 ^ (l + 1) - 1) with hm'_def
  have hle_mm' : m ≤ m' := by
    apply Nat.mul_le_mul_left
    have : 2 ^ l ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set d : ℕ → Ω → ℝ := fun i ω =>
    f (coupledChain g x₀ U i (m' : ℤ) ω) - f (coupledChain g x₀ U i (m : ℤ) ω)
  have hinc_eq : ∀ ω, increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
        levelEstimator g x₀ U f b' k 0 ω) l ω =
      (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, d i ω := by
    intro ω
    have hstep : increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
        levelEstimator g x₀ U f b' k 0 ω) l ω =
        levelEstimator g x₀ U f b' k (l + 1) ω - levelEstimator g x₀ U f b' k l ω := by
      cases l with
      | zero => rfl
      | succ l' => simp [increment]
    rw [hstep]
    simp only [levelEstimator, d, hm_def, hm'_def]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hkb'_pos : (0 : ℝ) < (k : ℝ) - (b' : ℝ) := by
    have : (2 : ℝ) * (b' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb'
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hd_memLp : ∀ i : ℕ, MemLp (d i) 2 P := fun i =>
    (memLp_f_coupledChain hM i m').sub (memLp_f_coupledChain hM i m)
  have hd_sq_int : ∀ i : ℕ, Integrable (fun ω => (d i ω) ^ 2) P := fun i =>
    (hd_memLp i).integrable_sq
  have hinc_memLp : MemLp (fun ω => increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
        levelEstimator g x₀ U f b' k 0 ω) l ω) 2 P := by
    have hfn : (fun ω => increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
        levelEstimator g x₀ U f b' k 0 ω) l ω) =
        fun ω => (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, d i ω :=
      funext hinc_eq
    rw [hfn]
    exact (memLp_finsetSum (Finset.Ico b' k) (fun i _ => hd_memLp i)).const_mul _
  have hpt : ∀ ω, (increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
        levelEstimator g x₀ U f b' k 0 ω) l ω) ^ 2 ≤
      (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, (d i ω) ^ 2 := by
    intro ω
    rw [hinc_eq ω, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico b' k) (f := fun i => d i ω)
    rw [Nat.card_Ico, Nat.cast_sub (by omega : b' ≤ k)] at hcs
    have h1 : (1 / ((k : ℝ) - (b' : ℝ))) ^ 2 * (∑ i ∈ Finset.Ico b' k, d i ω) ^ 2 ≤
        (1 / ((k : ℝ) - (b' : ℝ))) ^ 2 * (((k : ℝ) - (b' : ℝ)) * ∑ i ∈ Finset.Ico b' k, (d i ω) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    calc (1 / ((k : ℝ) - (b' : ℝ))) ^ 2 * (∑ i ∈ Finset.Ico b' k, d i ω) ^ 2
        ≤ (1 / ((k : ℝ) - (b' : ℝ))) ^ 2 * (((k : ℝ) - (b' : ℝ)) * ∑ i ∈ Finset.Ico b' k, (d i ω) ^ 2) := h1
      _ = (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, (d i ω) ^ 2 := by
            field_simp [hkb'_pos.ne']
  have hrhs_int : Integrable (fun ω => (1 / ((k : ℝ) - (b' : ℝ))) *
      ∑ i ∈ Finset.Ico b' k, (d i ω) ^ 2) P :=
    (integrable_finsetSum (Finset.Ico b' k) (fun i _ => hd_sq_int i)).const_mul _
  have hint_le : ∫ ω, (increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
        levelEstimator g x₀ U f b' k 0 ω) l ω) ^ 2 ∂P ≤
      (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, ∫ ω, (d i ω) ^ 2 ∂P := by
    calc ∫ ω, (increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
            levelEstimator g x₀ U f b' k 0 ω) l ω) ^ 2 ∂P
        ≤ ∫ ω, (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, (d i ω) ^ 2 ∂P :=
          integral_mono hinc_memLp.integrable_sq hrhs_int hpt
      _ = (1 / ((k : ℝ) - (b' : ℝ))) * ∫ ω, ∑ i ∈ Finset.Ico b' k, (d i ω) ^ 2 ∂P :=
          integral_const_mul _ _
      _ = (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, ∫ ω, (d i ω) ^ 2 ∂P := by
          rw [integral_finsetSum (Finset.Ico b' k) (fun i _ => hd_sq_int i)]
  have hd_bound : ∀ i : ℕ, ∫ ω, (d i ω) ^ 2 ∂P ≤ ν (i + m) := by
    intro i
    have hB := (proposition_B_1 hM (i : ℤ) (m : ℤ) (m' : ℤ) (by omega) (by omega)).2
    have hcast1 : ((i : ℤ) + (m : ℤ)) = ((i + m : ℕ) : ℤ) := by push_cast; ring
    have hcast2 : ((m' : ℤ) - (m : ℤ)) = ((m' - m : ℕ) : ℤ) := by omega
    change ∫ ω, (f (coupledChain g x₀ U (i : ℤ) (m' : ℤ) ω) -
        f (coupledChain g x₀ U (i : ℤ) (m : ℤ) ω)) ^ 2 ∂P ≤ ν (i + m)
    rw [hB, hcast1, hcast2]
    have hdiff_int : Integrable (fun ω => (f (coupledChain g x₀ U ((i + m : ℕ) : ℤ)
        ((m' - m : ℕ) : ℤ) ω) - f (coupledChain g x₀ U ((i + m : ℕ) : ℤ) 0 ω)) ^ 2) P :=
      ((memLp_f_coupledChain hM (i + m) (m' - m)).sub (hM.memLp_f (i + m))).integrable_sq
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => sq_nonneg _))
        hdiff_int.aestronglyMeasurable]
    have hcoup := hA1.coupling (i + m) (m' - m)
    calc (∫⁻ ω, ENNReal.ofReal ((f (coupledChain g x₀ U ((i + m : ℕ) : ℤ) ((m' - m : ℕ) : ℤ) ω) -
            f (coupledChain g x₀ U ((i + m : ℕ) : ℤ) 0 ω)) ^ 2) ∂P).toReal
        ≤ (ENNReal.ofReal (ν (i + m))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcoup
      _ = ν (i + m) := ENNReal.toReal_ofReal (hA1.seq.pos _).le
  have hsum_bound : ∑ i ∈ Finset.Ico b' k, ∫ ω, (d i ω) ^ 2 ∂P ≤
      ∑ i ∈ Finset.Ico b' k, ν (i + m) :=
    Finset.sum_le_sum (fun i _ => hd_bound i)
  have hreindex : ∑ i ∈ Finset.Ico b' k, ν (i + m) =
      ∑ i ∈ Finset.Ico (b' + m) (k * 2 ^ l), ν i := by
    have hk_eq : k + m = k * 2 ^ l := by
      rw [hm_def]
      have h2l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      calc k + k * (2 ^ l - 1) = k * (1 + (2 ^ l - 1)) := by ring
        _ = k * 2 ^ l := by congr 1; omega
    rw [← hk_eq]
    apply Finset.sum_nbij (· + m)
    · intro i hi
      simp only [Finset.mem_Ico] at hi ⊢
      omega
    · intro i₁ _ i₂ _ h
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨j - m, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
    · intro i _
      rfl
  calc ∫ ω, (increment (fun j ω => levelEstimator g x₀ U f b' k (j + 1) ω -
          levelEstimator g x₀ U f b' k 0 ω) l ω) ^ 2 ∂P
      ≤ (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, ∫ ω, (d i ω) ^ 2 ∂P := hint_le
    _ ≤ (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico b' k, ν (i + m) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = (1 / ((k : ℝ) - (b' : ℝ))) * ∑ i ∈ Finset.Ico (b' + m) (k * 2 ^ l), ν i := by
        rw [hreindex]
    _ = nuKL ν b' k l := by unfold nuKL; rw [hm_def]; ring
