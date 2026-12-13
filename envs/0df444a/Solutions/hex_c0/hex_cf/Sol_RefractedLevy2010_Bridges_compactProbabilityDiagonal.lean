-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactProbabilityDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:59.839557+00:00
-- url     : https://prove2.me/submissions/f05340b9-3462-44e9-a47e-f09d7f83520e

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℕ → ℕ → Ω → ℝ≥0∞)
    (hm : ∀ n ω, Monotone (fun k => R n k ω))
    (hProb : ∀ k : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n => P {ω | ε < R n k ω}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto (fun n => R (φ n) k ω) atTop (𝓝 0) := by
  let e (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1/((k : ℝ)+1))
  let p (k : ℕ) : ℝ≥0∞ := ((1/2 : ℝ≥0∞))^k
  have he k : 0 < e k := ENNReal.ofReal_pos.mpr (by positivity)
  have hp k : 0 < p k := pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (1/2 : ℝ≥0∞) ≠ 0))
  have hE : Tendsto e atTop (𝓝 0) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto
      (x := (0:ℝ))
    simpa only [e,ENNReal.ofReal_zero,Function.comp_def] using H.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hP (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, P {ω | e k < R n k ω} ≤ p k := by
    have hv := (tendsto_order.mp (hProb k (e k) (he k))).2 (p k) (hp k)
    exact eventually_atTop.1 (hv.mono fun _ h => h.le)
  choose N hN using hP
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k z => max (N (k+1)) (z+1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun k => by
    change φ k < max (N (k+1)) (φ k+1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _))
  have hφN (k : ℕ) : N k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  let E (k : ℕ) : Set Ω := {ω | e k < R (φ k) k ω}
  have hpSum : (∑' k,p k) ≠ ⊤ := by
    have h1 : (1/2 : ℝ≥0∞) < 1 := by norm_num
    dsimp [p]
    rw [ENNReal.tsum_geometric (1/2)]
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h1))
  have hSum : (∑' k,P (E k)) ≠ ⊤ :=
    ne_top_of_le_ne_top hpSum (ENNReal.tsum_le_tsum fun k => hN k _ (hφN k))
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ae_eventually_notMem hSum] with ω hω
  intro k
  have hBound : ∀ᶠ n in atTop, R (φ n) k ω ≤ e n := by
    filter_upwards [hω,eventually_ge_atTop k] with n hn hk
    exact (hm (φ n) ω hk).trans (le_of_not_gt hn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ => zero_le) hBound
