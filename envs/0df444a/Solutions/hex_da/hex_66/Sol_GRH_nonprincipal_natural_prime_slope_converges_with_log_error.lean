-- Prove2me | solution 1 for GRH.nonprincipal_natural_prime_slope_converges_with_log_error
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:23:45.179805+00:00
-- url     : https://prove2.me/submissions/56351c31-85cb-4669-9e7d-bba5dcb1189b

import Theorems.hex_30.hex_3c.Thm_GRH_nonprincipal_corrected_integer_ramps_log_saving
import Theorems.hex_d5.hex_1e.Thm_GRH_nonprincipal_prime_prefix_three_log_saving
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

set_option maxHeartbeats 450000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let s := fun k : ℕ => ∑ p ∈ range (k+1) with p.Prime, Real.log p*(χ (p:ZMod q)).re/p
    let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
      ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*(χ (n:ZMod q)).re/n
    Tendsto s atTop (𝓝 (-d)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |s k+d| ≤ C/(1+Real.log k) := by
  let b (p : ℕ) := (χ (p:ZMod q)).re
  let s (k : ℕ) := ∑ p ∈ range (k+1) with p.Prime, Real.log p*b p/p
  let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
    ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*b n/n
  obtain ⟨D,hD,hpre⟩ := GRH.nonprincipal_prime_prefix_three_log_saving q χ hχ
  obtain ⟨B,hB,hr⟩ := GRH.nonprincipal_corrected_integer_ramps_log_saving q χ hχ
  have error : ∀ᶠ k : ℕ in atTop, |s k+d| ≤ (B+D)/(1+Real.log k) := by
    filter_upwards [hr,eventually_ge_atTop 1] with k hk hk1
    let L := 1+Real.log k
    let A := ∑ p ∈ range (k+1) with p.Prime, Real.log p*b p
    let P := (∑ p ∈ range (k+1) with p.Prime, Real.log p*b p*max ((k:ℝ)/p-1) 0)+(k:ℝ)*d
    have hk' : (1:ℝ)≤k := by exact_mod_cast hk1
    have hk0 : 0 < (k:ℝ) := by linarith
    have hL : 1 ≤ L := by dsimp [L];linarith [Real.log_nonneg hk']
    have l0 : 0 < L := by linarith
    have pa : |P| * L ≤ B*(k:ℝ) := hk.2
    have aa : |A| * L^3 ≤ D*(k:ℝ) := by
      have eq : A = ∑ n ∈ range (k+1), (if n.Prime then Real.log n else 0)*b n := by
        dsimp [A]; rw [sum_filter]; apply sum_congr rfl; intro n _
        by_cases hn : n.Prime <;> simp [hn]
      rw [eq]; exact hpre k hk1
    have aa' : |A| * L ≤ D*(k:ℝ) := (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hL (by decide : (3:ℕ) ≠ 0)) (abs_nonneg _)).trans aa
    have id : P + A = (k:ℝ)*(s k+d) := by
      have hj : (∑ p ∈ range (k+1) with p.Prime, Real.log p*b p*max ((k:ℝ)/p-1) 0) =
          (k:ℝ)*s k-A := by
        dsimp only [s,A];rw [mul_sum,←sum_sub_distrib]
        apply sum_congr rfl;intro p hmem
        obtain ⟨hpk,hp⟩ := mem_filter.mp hmem
        have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
        have hle : 1≤(k:ℝ)/p := (one_le_div pp).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hpk))
        rw [max_eq_left (sub_nonneg.mpr hle)];ring
      dsimp only [P];rw [hj];ring
    apply (le_div_iff₀ l0).mpr
    apply (le_of_mul_le_mul_left (a := (k:ℝ)) _ hk0)
    have bound := mul_le_mul_of_nonneg_right (abs_add_le P A) l0.le
    rw [id,abs_mul,abs_of_nonneg hk0.le] at bound
    linarith only [pa,aa',bound]
  have hl : Tendsto (fun k : ℕ => (1:ℝ)+Real.log k) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have small : Tendsto (fun k : ℕ => (B+D)/(1+Real.log k)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds (x:=B+D)).mul (tendsto_inv_atTop_zero.comp hl)
  have lim : Tendsto (fun k : ℕ => s k+d) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using error) small
  refine ⟨?_, B+D,add_nonneg hB hD,error⟩
  change Tendsto s atTop (𝓝 (-d))
  simpa using lim.sub_const d
