-- Prove2me | solution 1 for PerishableInventory.k_level_ratio_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:56.546979+00:00
-- url     : https://prove2.me/submissions/f05b1fd6-b69f-475d-908f-ad9f035e950e

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_15.hex_bf.Thm_PerishableInventory_k_level_guarantee
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! `k_level_ratio_guarantee`: `C_K ≤ Γ_K(m) C*`. From Theorem 5 (`k_level_guarantee`),
`C_K - B ≤ Γ (C* - B)`, with `0 ≤ B ≤ C*` (`newsvendor_lower_bound`) and `Γ ≥ 1`.
For `Γ ≥ 1`, write `ω = log m / K` and `u = e^{ω/(m-1)} ≥ 1`, so `e^ω = u^{m-1}`.
Bernoulli gives `u^m ≥ 1 + m (u - 1)`, that is `u (m - e^ω) ≤ m - 1`, hence
`log ((m - 1)/(m - e^ω)) ≥ log u = ω/(m - 1)`. -/

/-- `Γ_K(m) ≥ 1` for `m ≥ 2` and `K ≥ 2`. -/
lemma ra_menuFactor_ge_one (m K : ℕ) (hm : 2 ≤ m) (hK : 2 ≤ K) : 1 ≤ menuFactor m K := by
  unfold menuFactor
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hK1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog : 0 < Real.log m := Real.log_pos (by linarith)
  set ω := Real.log m / K with hω
  have hω0 : 0 < ω := div_pos hlog (by linarith)
  have hωlt : ω < Real.log m := by
    rw [hω, div_lt_iff₀ (by linarith)]; nlinarith
  have hexp : Real.exp ω < m := by
    calc Real.exp ω < Real.exp (Real.log m) := Real.exp_lt_exp.2 hωlt
      _ = m := Real.exp_log (by linarith)
  have hm1' : 0 < (m : ℝ) - 1 := by linarith
  set u := Real.exp (ω / ((m : ℝ) - 1)) with hu
  have hu1 : 1 ≤ u := Real.one_le_exp (div_nonneg hω0.le hm1'.le)
  have hpow : Real.exp ω = u ^ (m - 1) := by
    rw [hu, ← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp
  have hum : u ^ m = u * u ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ u - 1 by linarith) m
  have e1 : (1 + (u - 1)) = u := by ring
  rw [e1, hum] at hbern
  have hkey : u * ((m : ℝ) - Real.exp ω) ≤ (m : ℝ) - 1 := by
    rw [hpow]
    nlinarith
  have hD : 0 < (m : ℝ) - Real.exp ω := by linarith
  have hratio : u ≤ ((m : ℝ) - 1) / ((m : ℝ) - Real.exp ω) := by
    rw [le_div_iff₀ hD]; linarith
  have hlogr : ω / ((m : ℝ) - 1) ≤ Real.log (((m : ℝ) - 1) / ((m : ℝ) - Real.exp ω)) := by
    have := Real.log_le_log (Real.exp_pos _) hratio
    rwa [Real.log_exp] at this
  calc (1 : ℝ) = ((m : ℝ) - 1) / ω * (ω / ((m : ℝ) - 1)) := by field_simp
    _ ≤ ((m : ℝ) - 1) / ω * Real.log (((m : ℝ) - 1) / ((m : ℝ) - Real.exp ω)) :=
        mul_le_mul_of_nonneg_left hlogr (div_nonneg hm1'.le hω0.le)

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (K : ℕ) (hK : 2 ≤ K) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) :
    menuCost μ m h p w K ≤ ENNReal.ofReal (menuFactor m K) * optCost μ m h p w := by
  have hR := ra_menuFactor_ge_one m K hm hK
  have hkl := k_level_guarantee μ hμ hint m hm K hK h p w hh hp hw
  have hB := newsvendor_lower_bound μ hμ hint m (by omega) h p w hh hp hw
  set B := ENNReal.ofReal (nvCost μ h p)
  set R := ENNReal.ofReal (menuFactor m K)
  have hR1 : 1 ≤ R := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hR
  calc menuCost μ m h p w K ≤ (menuCost μ m h p w K - B) + B := le_tsub_add
    _ ≤ R * (optCost μ m h p w - B) + B := by gcongr
    _ ≤ R * (optCost μ m h p w - B) + R * B := by
        gcongr
        exact le_mul_of_one_le_left zero_le hR1
    _ = R * (optCost μ m h p w - B + B) := by rw [mul_add]
    _ = R * optCost μ m h p w := by rw [tsub_add_cancel_of_le hB]
