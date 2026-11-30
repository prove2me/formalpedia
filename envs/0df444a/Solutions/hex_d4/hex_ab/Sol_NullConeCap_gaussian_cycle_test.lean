-- Prove2me | solution 1 for NullConeCap.gaussian_cycle_test
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:24:26.592396+00:00
-- url     : https://prove2.me/submissions/c1fddc23-ae83-413b-add5-93d9edb6d542

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter MeasureTheory
open scoped Topology



namespace NullConeCap
open Filter MeasureTheory
open scoped Topology
noncomputable section

def areaWeight (b σ s : ℝ) := Real.exp (-s) * Real.exp (-((s - b) ^ 2 / (2 * σ ^ 2)))
def lowerWeight (S b σ : ℝ) := Real.exp (-S - (S + |b|) ^ 2 / (2 * σ ^ 2))

theorem lowerWeight_pos (S b σ : ℝ) : 0 < lowerWeight S b σ := Real.exp_pos _

theorem area_weight_bounds {S b σ s : ℝ} (hs : s ∈ Set.Icc 0 S) (hσ : 0 < σ) :
    lowerWeight S b σ ≤ areaWeight b σ s ∧ areaWeight b σ s ≤ 1 := by
  obtain ⟨h0, hS⟩ := hs
  have hd : 0 < 2 * σ ^ 2 := by positivity
  have hsquare : (s-b) ^ 2 ≤ (S+|b|) ^ 2 :=
    sq_le_sq' (by linarith [le_abs_self b]) (by linarith [neg_abs_le b])
  have hdiv := div_le_div_of_nonneg_right hsquare hd.le
  unfold lowerWeight areaWeight
  rw [← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr
    exact sub_le_sub (neg_le_neg hS) hdiv
  · apply Real.exp_le_one_iff.mpr
    exact add_nonpos (neg_nonpos.mpr h0) (neg_nonpos.mpr (div_nonneg (sq_nonneg (s-b)) hd.le))

/-- A normalized state can have any spectral probability measure on the clock
window. No area eigenbasis or discrete spectrum is used. -/
theorem spectral_weight_bounds {S b σ : ℝ} (hσ : 0 < σ)
    (μ : Measure (Set.Icc (0 : ℝ) S)) [IsProbabilityMeasure μ] :
    lowerWeight S b σ ≤ ∫ s, areaWeight b σ s.1 ∂μ ∧
      (∫ s, areaWeight b σ s.1 ∂μ) ≤ 1 := by
  let g : Set.Icc (0 : ℝ) S → ℝ := fun s => areaWeight b σ s.1
  have bounds (s : Set.Icc (0 : ℝ) S) := area_weight_bounds (b := b) s.2 hσ
  have continuous_g : Continuous g := by unfold g areaWeight; fun_prop
  have integrable_g : Integrable g μ := (integrable_const (1 : ℝ)).mono'
    continuous_g.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((lowerWeight_pos S b σ).le.trans (bounds s).1)]
      exact (bounds s).2)
  constructor
  · simpa using integral_mono (μ := μ) (integrable_const (lowerWeight S b σ))
      integrable_g (fun s => (bounds s).1)
  · simpa using integral_mono (μ := μ) integrable_g (integrable_const (1 : ℝ))
      (fun s => (bounds s).2)

theorem quarter_response_parameters {K S m δ : ℝ} (hK : 0 ≤ K) (hm : 0 < m)
    (hδ : 0 < δ) :
    ∃ width : ℝ, 0 < width ∧ ∃ r : ℕ, 0 < r ∧
      K * Real.sqrt (width ^ 2 + S ^ 2 / (r * m)) ≤ δ / 4 := by
  let width := δ / (8 * (K+1))
  have hw : 0 < width := by dsimp [width]; positivity
  have hwδ : width * (8 * (K+1)) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨r, hr⟩ := exists_nat_gt (S ^ 2 / (width ^ 2 * m))
  have hr0 : 0 < (r : ℝ) := lt_of_le_of_lt (by positivity) hr
  have hrad : S ^ 2 / ((r : ℝ) * m) ≤ width ^ 2 := by
    apply (div_le_iff₀ (mul_pos hr0 hm)).2
    have h := (div_lt_iff₀ (by positivity : 0 < width ^ 2 * m)).mp hr
    linarith only [h, mul_left_comm (r : ℝ) (width ^ 2) m]
  have hs : Real.sqrt (width ^ 2 + S ^ 2 / (r * m)) ≤ 2 * width :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg width]⟩
  refine ⟨width, hw, r, by exact_mod_cast hr0, ?_⟩
  calc
    _ ≤ K * (2 * width) := mul_le_mul_of_nonneg_left hs hK
    _ ≤ _ := by nlinarith

def cycleWeight {Cycle : Type*} {r : ℕ} (w : Cycle → Fin r → ℝ) (P : Finset Cycle) :=
  ∑ c ∈ P, ∑ j, w c j

theorem cycle_weight_floor {Cycle : Type*} {r : ℕ} {w : Cycle → Fin r → ℝ}
    {m : ℝ} (floor : ∀ c j, m ≤ w c j) (P : Finset Cycle) :
    (P.card : ℝ) * (r : ℝ) * m ≤ cycleWeight w P := by
  classical
  calc
    _ = ∑ _c ∈ P, ∑ _j : Fin r, m := by simp [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => floor c j

/-- The signed amplitude is bounded above by a negative multiple of the number
of physical labels in a union of cycles. Both sums at the reflected cut are
already included in its normalized response. -/
theorem signed_rank_bound {Cycle : Type*} {r : ℕ} {w : Cycle → Fin r → ℝ}
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (floor : ∀ c j, m ≤ w c j)
    (response : Finset Cycle → ℝ) (quarter : ∀ P, P.Nonempty → |response P| ≤ δ / 4)
    (P : Finset Cycle) :
    cycleWeight w P * (response P - δ / 2) ≤ -(δ / 4 * (r : ℝ) * m) * P.card := by
  by_cases h : P.Nonempty
  · have mass := cycle_weight_floor floor P
    have pos : 0 ≤ cycleWeight w P := le_trans (by positivity) mass
    have q := (le_abs_self (response P)).trans (quarter P h)
    calc
      _ ≤ cycleWeight w P * (-(δ/4)) := mul_le_mul_of_nonneg_left (by linarith) pos
      _ ≤ ((P.card : ℝ) * r * m) * (-(δ/4)) :=
        mul_le_mul_of_nonpos_right mass (by linarith)
      _ = _ := by ring
  · have hp := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hp, cycleWeight]

theorem signed_cycle_divergence {Cycle : Type*} [Infinite Cycle] {r : ℕ} (hr : 0 < r)
    {w : Cycle → Fin r → ℝ} {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (floor : ∀ c j, m ≤ w c j) (response : Finset Cycle → ℝ)
    (quarter : ∀ P, P.Nonempty → |response P| ≤ δ / 4) :
    Tendsto (fun P => cycleWeight w P * (response P - δ/2)) atTop atBot := by
  have hc : Tendsto (fun P : Finset Cycle => (P.card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_card_atTop_atTop
  have hrate : 0 < δ / 4 * (r : ℝ) * m :=
    mul_pos (mul_pos (div_pos hδ (by norm_num)) (Nat.cast_pos.mpr hr)) hm
  have hbound := hc.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)
  exact tendsto_atBot.2 fun B => ((tendsto_atBot.1 hbound) B).mono
    fun P hp => (signed_rank_bound hm hδ floor response quarter P).trans hp

/-- Apply (5.32) and (D.25) to the actual Gaussian cap weights, allowing
different area spectral measures for every physical basis state. -/
theorem checked_gaussian_cycle_test (Cycle : Type*) [Infinite Cycle] {K S b σ δ : ℝ}
    (hK : 0 ≤ K) (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ width : ℝ, 0 < width ∧ ∃ r : ℕ, 0 < r ∧
      ∀ (μ : Cycle → Fin r → Measure (Set.Icc (0 : ℝ) S)),
        (∀ c j, IsProbabilityMeasure (μ c j)) → ∀ (response : Finset Cycle → ℝ),
        (∀ P, P.Nonempty → |response P| ≤ K * Real.sqrt
          (width ^ 2 + S ^ 2 / (r * lowerWeight S b σ))) →
        Tendsto (fun P => cycleWeight (fun c j => ∫ s, areaWeight b σ s.1 ∂(μ c j)) P *
          (response P - δ / 2)) atTop atBot := by
  obtain ⟨width, hw, r, hr, bound⟩ := quarter_response_parameters
    (S := S) hK (lowerWeight_pos S b σ) hδ
  refine ⟨width, hw, r, hr, ?_⟩
  intro μ prob response spread
  apply signed_cycle_divergence hr (lowerWeight_pos S b σ) hδ _ response
  · exact fun P hP => (spread P hP).trans bound
  · intro c j
    let : IsProbabilityMeasure (μ c j) := prob c j
    exact (spectral_weight_bounds hσ (μ c j)).1

end
end NullConeCap


theorem solution (Cycle : Type*) [Infinite Cycle] {K S b σ δ : ℝ}
    (hK : 0 ≤ K) (hσ : 0 < σ) (hδ : 0 < δ) :
    let lower : ℝ := Real.exp (-S - (S + |b|) ^ 2 / (2 * σ ^ 2))
    let weight : Set.Icc (0 : ℝ) S → ℝ := fun s =>
      Real.exp (-s.1) * Real.exp (-((s.1 - b) ^ 2 / (2 * σ ^ 2)))
    ∃ width : ℝ, 0 < width ∧ ∃ r : ℕ, 0 < r ∧
      ∀ (μ : Cycle → Fin r → Measure (Set.Icc (0 : ℝ) S)),
        (∀ c j, IsProbabilityMeasure (μ c j)) → ∀ (response : Finset Cycle → ℝ),
        (∀ P, P.Nonempty → |response P| ≤ K * Real.sqrt
          (width ^ 2 + S ^ 2 / (r * lower))) →
        Tendsto (fun P => (∑ c ∈ P, ∑ j, ∫ s, weight s ∂(μ c j)) *
          (response P - δ / 2)) atTop atBot := by
  exact NullConeCap.checked_gaussian_cycle_test Cycle hK hσ hδ
