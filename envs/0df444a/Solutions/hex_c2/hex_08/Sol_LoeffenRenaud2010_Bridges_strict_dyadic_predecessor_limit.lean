-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.strict_dyadic_predecessor_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:47:29.554803+00:00
-- url     : https://prove2.me/submissions/45f4d348-d163-4724-b713-cf8e330f839d

import Theorems.hex_da.hex_85.Thm_AvramDividend_Classical_avram_ws01e_b_scaled_dyadic_ceiling_horizon_limit
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (s T : ℝ≥0) (hs : 0 < s) (hT : 0 < T) (hsT : s ≤ T) :
    let k (n : ℕ) := Nat.ceil (((s/T : ℝ≥0):ℝ)*(2:ℝ)^n)
    let a (n : ℕ) := ((k n-1 : ℕ) : ℝ≥0)/(2:ℝ≥0)^n*T
    let b (n : ℕ) := (k n : ℝ≥0)/(2:ℝ≥0)^n*T
    (∀ n, 0 < k n ∧ a n < s ∧ s ≤ b n ∧ b n ≤ T) ∧
    Tendsto a atTop (𝓝[<] s) ∧ Tendsto b atTop (𝓝[Ici s] s) := by
  let k (n : ℕ) := Nat.ceil (((s/T : ℝ≥0):ℝ)*(2:ℝ)^n)
  let a (n : ℕ) := ((k n-1 : ℕ) : ℝ≥0)/(2:ℝ≥0)^n*T
  let b (n : ℕ) := (k n : ℝ≥0)/(2:ℝ≥0)^n*T
  obtain ⟨hb,hB⟩ := AvramDividend.Classical.avram_ws01e_b_scaled_dyadic_ceiling_horizon_limit s T hT hsT
  have hk (n : ℕ) : 0 < k n := by
    exact Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast div_pos hs hT) (by positivity))
  have ha (n : ℕ) : a n < s := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ (((s/T : ℝ≥0):ℝ)*(2:ℝ)^n) by positivity)
    have hC : (k n : ℝ) = ((k n-1 : ℕ) : ℝ)+1 := by exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ k n from hk n) : k n-1+1=k n).symm
    change (k n : ℝ) < (((s/T : ℝ≥0):ℝ)*(2:ℝ)^n)+1 at H
    rw [hC,add_lt_add_iff_right] at H
    apply NNReal.coe_lt_coe.mp
    change ((k n-1 : ℕ) : ℝ)/(2:ℝ)^n*(T:ℝ) < (s:ℝ)
    have hPow : 0 < (2:ℝ)^n := by positivity
    rw [NNReal.coe_div] at H
    have HH := (div_lt_iff₀ hPow).mpr H
    exact (lt_div_iff₀ (show 0 < (T:ℝ) by exact_mod_cast hT)).mp HH
  have hab (n : ℕ) : (a n : ℝ) = (b n : ℝ) - (T:ℝ)/(2:ℝ)^n := by
    change ((k n-1 : ℕ) : ℝ)/(2:ℝ)^n*(T:ℝ) =
      (k n : ℝ)/(2:ℝ)^n*(T:ℝ)-(T:ℝ)/(2:ℝ)^n
    rw [Nat.cast_sub (show 1 ≤ k n from hk n),Nat.cast_one]
    ring
  have hz : Tendsto (fun n : ℕ => (T:ℝ)/(2:ℝ)^n) atTop (𝓝 0) := by
    have H := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by positivity) (by norm_num)
    simpa [div_eq_mul_inv,inv_pow] using H.const_mul (T:ℝ)
  have hlim : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 (s:ℝ)) := by
    simp_rw [hab]
    simpa [b,k] using (NNReal.continuous_coe.continuousAt.tendsto.comp hB).sub hz
  change (∀ n, 0 < k n ∧ a n < s ∧ s ≤ b n ∧ b n ≤ T) ∧
    Tendsto a atTop (𝓝[<] s) ∧ Tendsto b atTop (𝓝[Ici s] s)
  refine ⟨fun n => ⟨hk n,ha n,(hb n).1,(hb n).2⟩,?_ ,?_⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp hlim,Eventually.of_forall ha⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨hB,Eventually.of_forall (fun n => (hb n).1)⟩
