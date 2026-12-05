-- Prove2me | solution 1 for ErlangA.Abandonment.jagerman_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:28.854328+00:00
-- url     : https://prove2.me/submissions/74dc5ce4-3028-4901-8e2c-370e4fc236d2

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Theorems.hex_fb.hex_71.Thm_ErlangA_Abandonment_erlang_tendsto_of_load
open Filter Topology ErlangA.Abandonment

theorem solution (μ ρ : ℝ) (hμ : 0 < μ) (hρ : 1 < ρ) :
    Asymptotics.IsEquivalent atTop
      (fun N : ℕ => KellyStochasticNetworks.erlang ((N : ℝ) * μ * ρ / μ) N)
      (fun N : ℕ => (ρ / (ρ - 1) - ρ / (ρ - 1) ^ 3 * (1 / (N : ℝ))
        + (2 * ρ ^ 2 + ρ) / (ρ - 1) ^ 5 * (1 / (N : ℝ) ^ 2))⁻¹) := by
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have hden0 : ρ / (ρ - 1) ≠ 0 := div_ne_zero hρ0 (sub_pos.mpr hρ).ne'
  have hlim : (ρ / (ρ - 1))⁻¹ = 1 - 1 / ρ := by rw [inv_div, sub_div, div_self hρ0]
  have hE := (erlang_tendsto_of_load μ ρ (fun N : ℕ => (N : ℝ) * μ * ρ) (fun _ => 1)
    hμ hρ (by intro N hN; exact zero_lt_one)
    (by simp only [sub_self, zero_div] <;> exact tendsto_const_nhds)).1
  rw [← hlim] at hE
  have hN : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hN2 : Tendsto (fun N : ℕ => 1 / (N : ℝ)^2) atTop (𝓝 0) := by
    simpa only [div_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using hN.pow 2
  have hden : Tendsto (fun N : ℕ => ρ / (ρ - 1) - ρ / (ρ - 1)^3 * (1 / (N : ℝ))
      + (2 * ρ^2 + ρ) / (ρ - 1)^5 * (1 / (N : ℝ)^2)) atTop (𝓝 (ρ / (ρ - 1))) := by
    simpa only [mul_zero, sub_zero, add_zero] using
      (((tendsto_const_nhds (x := ρ / (ρ - 1))).sub (hN.const_mul (ρ / (ρ - 1)^3))).add
        (hN2.const_mul ((2 * ρ^2 + ρ) / (ρ - 1)^5)))
  have hc := inv_ne_zero hden0
  exact ((Asymptotics.isEquivalent_const_iff_tendsto hc).2 hE).trans
    ((Asymptotics.isEquivalent_const_iff_tendsto hc).2 (hden.inv₀ hden0)).symm
