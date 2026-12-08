-- Prove2me | solution 1 for Noba2018.Periodic.barrier_record_payment_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:22:06.41165+00:00
-- url     : https://prove2.me/submissions/1095403a-5dbb-4418-8888-419fabe0a9a9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ)
    (T : ℕ → Ω → ℝ≥0) (ω : Ω) (hmono : StrictMono (fun n => T n ω)) :
    (∀ n, paidBefore T (barrierPayments L x b T) (T n ω) ω = barrierRecord L x b T ω n) ∧
    (∀ n, paid T (barrierPayments L x b T) (T n ω) ω = barrierRecord L x b T ω (n+1)) ∧
    (∀ n, barrierPayments L x b T n ω = max 0
      (available L x T (barrierPayments L x b T) n ω-b)) ∧
    (∀ n, reserve L x T (barrierPayments L x b T) (T n ω) ω =
      min b (available L x T (barrierPayments L x b T) n ω)) := by
  let R := barrierRecord L x b T ω
  have htelescope (n : ℕ) :
      ∑ i ∈ Finset.range n, barrierPayments L x b T i ω = R n := by
    induction n with
    | zero => simp [R,barrierRecord]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change R n + (R (n+1)-R n) = R (n+1)
      ring
  have hpre (n : ℕ) : paidBefore T (barrierPayments L x b T) (T n ω) ω = R n := by
    unfold paidBefore
    rw [tsum_eq_sum (s := Finset.range n)]
    · apply (Finset.sum_congr rfl ?_).trans (htelescope n)
      intro i hi
      rw [if_pos (hmono (Finset.mem_range.1 hi))]
    · intro i hi
      simp only [Finset.mem_range] at hi
      rw [if_neg (mt hmono.lt_iff_lt.1 hi)]
  have hpost (n : ℕ) : paid T (barrierPayments L x b T) (T n ω) ω = R (n+1) := by
    unfold paid
    rw [tsum_eq_sum (s := Finset.range (n+1))]
    · apply (Finset.sum_congr rfl ?_).trans (htelescope (n+1))
      intro i hi
      rw [if_pos (hmono.monotone (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))]
    · intro i hi
      rw [if_neg (fun h => hi (Finset.mem_range.2 (Nat.lt_succ_of_le (hmono.le_iff_le.1 h))))]
  have hf (n : ℕ) : barrierPayments L x b T n ω = max 0
      (available L x T (barrierPayments L x b T) n ω-b) := by
    unfold available
    rw [hpre]
    change max (R n) (x+L.X (T n ω) ω-b) - R n =
      max 0 (x+L.X (T n ω) ω-R n-b)
    rcases le_total (R n) (x+L.X (T n ω) ω-b) with h|h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  refine ⟨hpre,hpost,hf,?_⟩
  intro n
  unfold reserve riskProcess available
  rw [hpost,hpre]
  change x+L.X (T n ω) ω-max (R n) (x+L.X (T n ω) ω-b) =
    min b (x+L.X (T n ω) ω-R n)
  rcases le_total (R n) (x+L.X (T n ω) ω-b) with h|h
  · rw [max_eq_right h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right (by linarith)]


