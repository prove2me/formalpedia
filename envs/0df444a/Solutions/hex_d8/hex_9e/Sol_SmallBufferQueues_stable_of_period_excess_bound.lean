-- Prove2me | solution 1 for SmallBufferQueues.stable_of_period_excess_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:46:38.196481+00:00
-- url     : https://prove2.me/submissions/f633e168-4fcb-4680-b38b-6ea27e2b14e9

import Definitions.hex_f3.hex_3e.Def_SmallBufferQueues_IsStable

open MeasureTheory SmallBufferQueues
open scoped ENNReal NNReal

theorem solution {n m : ℕ} (S : System n m) (π : Policy n m) (x₀ : State n m)
    (T : ℕ) (hT : 0 < T) (b : Fin n → ℕ) (C : ℝ≥0)
    (hC : ∀ k : ℕ, ∫⁻ ω, (↑(∑ i, ((traj S π x₀ ω (k*T)).queue i - b i)) : ℝ≥0∞)
        ∂(pathLaw n m) ≤ C) : IsStable S π x₀ := by
  classical
  let D := (∑ i, b i) + n*T + m
  refine ⟨C + (D : ℕ), fun t => ?_⟩
  let k := t / T
  have htime : k*T + t%T = t := by simpa [k, Nat.mul_comm] using Nat.div_add_mod t T
  have hqueue (ω : ℕ → Noise n m) (i : Fin n) (u : ℕ) :
      (traj S π x₀ ω (k*T+u)).queue i ≤ (traj S π x₀ ω (k*T)).queue i + u := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.add_succ, traj]
      simp only [step, afterArrival]
      split <;> omega
  have hbound (ω : ℕ → Noise n m) : (traj S π x₀ ω t).packets ≤
      (∑ i, ((traj S π x₀ ω (k*T)).queue i - b i)) + D := by
    have hq (i : Fin n) : (traj S π x₀ ω t).queue i ≤
        ((traj S π x₀ ω (k*T)).queue i - b i) + b i + T := by
      have := hqueue ω i (t%T)
      rw [htime] at this
      have := Nat.mod_lt t hT
      omega
    have hbuf (j : Fin m) : (if (traj S π x₀ ω t).buf j then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have h := Nat.add_le_add (Finset.sum_le_sum (s := Finset.univ) fun i _ => hq i) (Finset.sum_le_sum (s := Finset.univ) fun j _ => hbuf j)
    simpa [State.packets, D, Finset.sum_add_distrib, Nat.add_assoc] using h
  have : IsProbabilityMeasure (pathLaw n m) := by unfold pathLaw; infer_instance
  calc
    _ ≤ ∫⁻ ω, (↑(∑ i, ((traj S π x₀ ω (k*T)).queue i - b i)) : ℝ≥0∞) + D ∂(pathLaw n m) := by
      apply lintegral_mono
      intro ω
      dsimp only
      exact_mod_cast hbound ω
    _ = (∫⁻ ω, (↑(∑ i, ((traj S π x₀ ω (k*T)).queue i - b i)) : ℝ≥0∞) ∂(pathLaw n m)) + D := by
      rw [lintegral_add_right _ measurable_const, lintegral_const]
      simp
    _ ≤ _ := by simpa using add_le_add_right (hC k) (↑D : ℝ≥0∞)
