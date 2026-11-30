-- Prove2me | solution 1 for NullConeCap.signed_cycles_of_spectral_boost
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:21:42.719388+00:00
-- url     : https://prove2.me/submissions/cce36bbf-4129-452b-b75d-a1f68f5cedc9

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Theorems.hex_dd.hex_a9.Thm_NullConeCap_spectral_boost_response

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ClockBoostProof8
noncomputable section

def cycleWeight {Cycle : Type*} {r : ℕ} (w : Cycle → Fin r → ℝ) (P : Finset Cycle) :=
  ∑ c ∈ P, ∑ j, w c j

theorem cycle_weight_floor {Cycle : Type*} {r : ℕ} {w : Cycle → Fin r → ℝ}
    {m : ℝ} (floor : ∀ c j, m ≤ w c j) (P : Finset Cycle) :
    (P.card : ℝ) * (r : ℝ) * m ≤ cycleWeight w P := by
  classical
  calc
    _ = ∑ _c ∈ P, ∑ _j : Fin r, m := by simp [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => floor c j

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

end
end ClockBoostProof8

open ClockBoostProof8

theorem solution {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure X} (T : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (s : X → ℝ)
    {Cycle : Type*} [Infinite Cycle] {r : ℕ}
    (hr : 0 < r) (weights : Cycle → Fin r → ℝ) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (floor : ∀ c j, m ≤ weights c j) (η s₀ B : ℝ) (O : H →L[ℂ] H)
    (v w : Finset Cycle → H)
    (unit : ∀ P, P.Nonempty → ‖v P‖ = 1 ∧ ‖w P‖ = 1)
    (phase : ∀ P, P.Nonempty → ∀ᵐ x ∂μ,
      T (w P) x = (Complex.exp (Complex.I * (((η / (2 * Real.pi)) * (s x - s₀) : ℝ) : ℂ))) * T (v P) x)
    (moment : ∀ P, P.Nonempty → Integrable (fun x => (s x - s₀) ^ 2 * ‖T (v P) x‖ ^ 2) μ)
    (spread : ∀ P, P.Nonempty → (∫ x, (s x - s₀) ^ 2 * ‖T (v P) x‖ ^ 2 ∂μ) ≤ B)
    (quarter : |η| * ‖O‖ / Real.pi * Real.sqrt B ≤ δ / 4) :
    Tendsto (fun P => (∑ c ∈ P, ∑ j, weights c j) *
      ((inner ℂ (w P) (O (w P))).re - (inner ℂ (v P) (O (v P))).re - δ / 2)) atTop atBot := by
  apply signed_cycle_divergence hr hm hδ floor
  intro P hP
  exact (NullConeCap.spectral_boost_response T s η s₀ B O (v P) (w P) (unit P hP).1 (unit P hP).2
    (phase P hP) (moment P hP) (spread P hP)).trans quarter
