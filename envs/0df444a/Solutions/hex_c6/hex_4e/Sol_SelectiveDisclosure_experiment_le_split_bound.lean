-- Prove2me | solution 1 for SelectiveDisclosure.experiment_le_split_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:36.658101+00:00
-- url     : https://prove2.me/submissions/092d72b3-7283-41b7-9022-e48bbe741652

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace ExpSplit

variable {Θ : Type*} [Fintype Θ]

noncomputable def P (μ : Θ → ℝ) (e : Experiment Θ) (s : ℕ) : ℝ := ∑ θ, μ θ * (e θ s).toReal

theorem summable_toReal (q : PMF ℕ) : Summable fun s => (q s).toReal :=
  ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)

theorem tsum_toReal (q : PMF ℕ) : ∑' s, (q s).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top q x), q.tsum_coe, ENNReal.toReal_one]

theorem summable_term (μ : Θ → ℝ) (e : Experiment Θ) (θ : Θ) :
    Summable fun s => μ θ * (e θ s).toReal := (summable_toReal (e θ)).mul_left _

theorem summable_P (μ : Θ → ℝ) (e : Experiment Θ) : Summable (P μ e) :=
  summable_sum fun θ _ => summable_term μ e θ

theorem P_nonneg {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (s : ℕ) : 0 ≤ P μ e s :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg

theorem tsum_P {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) : ∑' s, P μ e s = 1 := by
  unfold P
  rw [Summable.tsum_finsetSum fun θ _ => summable_term μ e θ]
  simp_rw [(summable_toReal _).tsum_mul_left, tsum_toReal, mul_one]
  exact hμ.2

theorem P_mul_post {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (s : ℕ) (θ : Θ) :
    P μ e s * postOf μ e s θ = μ θ * (e θ s).toReal := by
  unfold postOf
  by_cases h : P μ e s = 0
  · have h0 : μ θ * (e θ s).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg)).1 h θ
        (Finset.mem_univ θ)
    rw [h, zero_mul, h0]
  · rw [show ∑ θ', μ θ' * (e θ' s).toReal = P μ e s from rfl, mul_div_cancel₀ _ h]

theorem post_simplex {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {e : Experiment Θ} {s : ℕ}
    (h : P μ e s ≠ 0) : postOf μ e s ∈ stdSimplex ℝ Θ := by
  have hpos : 0 < P μ e s := lt_of_le_of_ne (P_nonneg hμ e s) (Ne.symm h)
  refine ⟨fun θ => div_nonneg (mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg) hpos.le, ?_⟩
  unfold postOf
  rw [← Finset.sum_div, show ∑ θ', μ θ' * (e θ' s).toReal = P μ e s from rfl, div_self h]

theorem trunc_le (W : (Θ → ℝ) → ℝ) {B : ℝ} (hB : ∀ q ∈ stdSimplex ℝ Θ, |W q| ≤ B)
    {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {C : ℝ}
    (hC : ∀ (n : ℕ) (w : Fin n → ℝ) (b : Fin n → Θ → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, b i ∈ stdSimplex ℝ Θ) → (∀ θ, ∑ i, w i * b i θ = μ θ) → ∑ i, w i * W (b i) ≤ C)
    (e : Experiment Θ) (n : ℕ) :
    ∑ s ∈ Finset.range n, P μ e s * W (postOf μ e s) ≤
      C + B * (1 - ∑ s ∈ Finset.range n, P μ e s) := by
  classical
  have hP0 : ∀ s, 0 ≤ P μ e s := P_nonneg hμ e
  set R := 1 - ∑ s ∈ Finset.range n, P μ e s with hR
  have hjoint : ∀ θ, ∑ s ∈ Finset.range n, P μ e s * postOf μ e s θ ≤ μ θ := by
    intro θ
    simp only [P_mul_post hμ e]
    calc ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal ≤ ∑' s, μ θ * (e θ s).toReal :=
          (summable_term μ e θ).sum_le_tsum _ fun s _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg
      _ = μ θ := by rw [(summable_toReal _).tsum_mul_left, tsum_toReal, mul_one]
  set rem : Θ → ℝ := fun θ => μ θ - ∑ s ∈ Finset.range n, P μ e s * postOf μ e s θ with hrem
  have hrem0 : ∀ θ, 0 ≤ rem θ := fun θ => sub_nonneg.2 (hjoint θ)
  have hremsum : ∑ θ, rem θ = R := by
    simp only [hrem, hR, Finset.sum_sub_distrib, hμ.2]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [P_mul_post hμ e]
    rfl
  have hR0 : 0 ≤ R := by rw [← hremsum]; exact Finset.sum_nonneg fun θ _ => hrem0 θ
  set r : Θ → ℝ := if R = 0 then μ else fun θ => rem θ / R with hr
  have hrS : r ∈ stdSimplex ℝ Θ := by
    by_cases h0 : R = 0
    · simp only [hr, if_pos h0]; exact hμ
    · simp only [hr, if_neg h0]
      refine ⟨fun θ => div_nonneg (hrem0 θ) hR0, ?_⟩
      rw [← Finset.sum_div, hremsum, div_self h0]
  have hRr : ∀ θ, R * r θ = rem θ := by
    intro θ
    by_cases h0 : R = 0
    · simp only [hr, h0, zero_mul, if_true]
      have : ∀ θ', rem θ' = 0 := fun θ' =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => hrem0 θ)).1 (hremsum.trans h0) θ' (by simp)
      exact (this θ).symm
    · simp only [hr, if_neg h0]; field_simp
  set bb : Fin n → Θ → ℝ := fun j => if P μ e j = 0 then μ else postOf μ e j with hbb
  have e1 : ∀ (j : Fin n) θ, P μ e j * bb j θ = P μ e j * postOf μ e j θ := fun j θ => by
    simp only [hbb]; split_ifs with h
    · rw [h, zero_mul, zero_mul]
    · rfl
  have e2 : ∀ j : Fin n, P μ e j * W (bb j) = P μ e j * W (postOf μ e j) := fun j => by
    simp only [hbb]; split_ifs with h
    · rw [h, zero_mul, zero_mul]
    · rfl
  have hsplit := hC (n + 1) (Fin.lastCases R fun j => P μ e j) (Fin.lastCases r bb)
    (fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]; exact hR0
      · simp only [Fin.lastCases_castSucc]; exact hP0 j)
    (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [Fin.sum_univ_eq_sum_range (fun s => P μ e s) n, hR]; ring)
    (fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]; exact hrS
      · simp only [Fin.lastCases_castSucc, hbb]
        split_ifs with h
        · exact hμ
        · exact post_simplex hμ h)
    (fun θ => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, e1]
      rw [Fin.sum_univ_eq_sum_range (fun s => P μ e s * postOf μ e s θ) n, hRr θ, hrem]; ring)
  rw [Fin.sum_univ_castSucc] at hsplit
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, e2] at hsplit
  rw [Fin.sum_univ_eq_sum_range (fun s => P μ e s * W (postOf μ e s)) n] at hsplit
  have hWr : -B ≤ W r := (abs_le.1 (hB r hrS)).1
  nlinarith [mul_le_mul_of_nonneg_left hWr hR0]

theorem main (W : (Θ → ℝ) → ℝ) {B : ℝ} (hB : ∀ q ∈ stdSimplex ℝ Θ, |W q| ≤ B)
    {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {C : ℝ}
    (hC : ∀ (n : ℕ) (w : Fin n → ℝ) (b : Fin n → Θ → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, b i ∈ stdSimplex ℝ Θ) → (∀ θ, ∑ i, w i * b i θ = μ θ) → ∑ i, w i * W (b i) ≤ C)
    (e : Experiment Θ) :
    ∑' s, P μ e s * W (postOf μ e s) ≤ C := by
  have hsum : Summable fun s => P μ e s * W (postOf μ e s) :=
    Summable.of_norm_bounded ((summable_P μ e).mul_right B) fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P_nonneg hμ e s)]
      by_cases h : P μ e s = 0
      · rw [h]; simp
      · exact mul_le_mul_of_nonneg_left (hB _ (post_simplex hμ h)) (P_nonneg hμ e s)
  have h1 : Tendsto (fun n => ∑ s ∈ Finset.range n, P μ e s * W (postOf μ e s)) atTop
      (𝓝 (∑' s, P μ e s * W (postOf μ e s))) := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => C + B * (1 - ∑ s ∈ Finset.range n, P μ e s)) atTop
      (𝓝 (C + B * (1 - 1))) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_))
    rw [← tsum_P hμ e]
    exact (summable_P μ e).hasSum.tendsto_sum_nat
  have := le_of_tendsto_of_tendsto' h1 h2 (fun n => trunc_le W hB hμ hC e n)
  simpa using this

end ExpSplit

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ : Type*} [Fintype Θ] (W : (Θ → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ q ∈ stdSimplex ℝ Θ, |W q| ≤ B) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {C : ℝ}
    (hC : ∀ (n : ℕ) (w : Fin n → ℝ) (b : Fin n → Θ → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, b i ∈ stdSimplex ℝ Θ) → (∀ θ, ∑ i, w i * b i θ = μ θ) → ∑ i, w i * W (b i) ≤ C)
    (e : Experiment Θ) :
    ∑' s, (∑ θ, μ θ * (e θ s).toReal) * W (postOf μ e s) ≤ C :=
  ExpSplit.main W hB hμ hC e
