-- Prove2me | solution 1 for Mata2024.Bridges.rawStrictPolicyPrefixLocality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:58.397397+00:00
-- url     : https://prove2.me/submissions/8a145997-5fd6-4521-8619-e422f933d892

import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {E : Type} (G : (t : ℝ≥0) → (Iic t→E)→ℝ)
    (X Y : ℝ≥0→E) (T t : ℝ≥0) (ht : t<T)
    (h : ∀ s < T, X s = Y s) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (s : ℝ≥0) := Nat.ceil ((s:ℝ)*(2:ℝ)^n)+1
    (limUnder atTop (fun n => G (d n (C n t)) (fun s => X s.val))) =
      limUnder atTop (fun n => G (d n (C n t)) (fun s => Y s.val)) := by
  dsimp only
  unfold limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [((Mata2024.Bridges.strictDyadicApproximants).2 t).2.eventually_lt_const ht] with n hn
  congr 1
  funext s
  exact h s.val (s.property.trans_lt hn)
