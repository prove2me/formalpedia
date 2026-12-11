-- Prove2me | solution 2 for Mata2024.Bridges.rawStrictPolicyPrefixLocality
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:04:37.011192+00:00
-- url     : https://prove2.me/submissions/ebca2a3a-f386-4c02-ba22-5152e5ffd44c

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
  intro d C
  have hgap : (0:ℝ) < (T:ℝ) - t := by
    have := ht; rw [← NNReal.coe_lt_coe] at this; linarith
  have hev : ∀ᶠ n in atTop, d n (C n t) < T := by
    have h2 : Tendsto (fun n : ℕ => (2:ℝ) * (1/2)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2
    filter_upwards [h2.eventually (gt_mem_nhds hgap)] with n hn
    rw [← NNReal.coe_lt_coe]
    simp only [d, C]
    push_cast
    have hp : (0:ℝ) < 2^n := by positivity
    have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (t:ℝ)*2^n by positivity)
    rw [div_lt_iff₀ hp]
    have e : (2:ℝ) * (1/2)^n * 2^n = 2 := by rw [mul_assoc, ← mul_pow]; norm_num
    have := mul_lt_mul_of_pos_right hn hp
    rw [e] at this
    nlinarith
  have heq : (fun n => G (d n (C n t)) (fun s => X s.val)) =ᶠ[atTop]
      (fun n => G (d n (C n t)) (fun s => Y s.val)) := by
    filter_upwards [hev] with n hn
    congr 1; funext s; exact h s.val (lt_of_le_of_lt s.2 hn)
  unfold limUnder
  rw [Filter.map_congr heq]
