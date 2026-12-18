-- Prove2me | solution 1 for AdessoEoF.eq_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:50:01.968164+00:00
-- url     : https://prove2.me/submissions/2b6b0021-2b1c-43fd-85e2-25ed89ce0ef2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Theorems.hex_4f.hex_ab.Thm_AdessoEoF_eq_9

set_option autoImplicit false

open scoped ENNReal

open AdessoEoF

namespace WE10

/-- The balanced choice `q = (1 − δ)/(1 + δ)` at `t = 1`. -/
lemma key (e X : ℝ≥0∞)
    (h9 : ∀ q : ℝ, 0 < q → q < 1 →
      ENNReal.ofReal (calE q + lam q 1 * dt 1 q) ≤ X + ENNReal.ofReal (lam q 1) * e) :
    ENNReal.ofReal (balancedBound e.toReal) ≤ X := by
  unfold balancedBound
  split_ifs with hδ
  swap
  · simp
  obtain ⟨hδ0, hδ1⟩ := hδ
  set δ := e.toReal with hδdef
  have hetop : e ≠ ⊤ := by
    intro h; rw [hδdef, h, ENNReal.toReal_top] at hδ0; exact lt_irrefl 0 hδ0
  have heq : e = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hetop).symm
  set q := (1 - δ) / (1 + δ) with hqdef
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by rw [hqdef, div_lt_one (by linarith)]; linarith
  have h := h9 q hq0 hq1
  have hdt : dt 1 q = δ := by
    unfold dt
    rw [hqdef]
    have h1 : (1 + δ) ≠ 0 := by linarith
    have h2 : (1 + δ) ^ 2 - (1 - δ) ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  have hcal : calE q = gFun ((1 - δ) ^ 2 / (4 * δ)) := by
    unfold calE
    congr 1
    have h1 : (1 + δ) ≠ 0 := by linarith
    have h2 : δ ≠ 0 := by linarith
    have h3 : 1 - q ^ 2 = 4 * δ / (1 + δ) ^ 2 := by
      rw [hqdef, div_pow]; field_simp; ring
    rw [h3, hqdef, div_pow]
    field_simp
  have hlam : 0 ≤ lam q 1 := by
    unfold lam
    have hl : Real.log q < 0 := Real.log_neg hq0 hq1
    apply div_nonneg
    · nlinarith
    · nlinarith
  rw [hdt, heq, ← ENNReal.ofReal_mul hlam] at h
  rw [← hcal]
  by_cases hA : 0 ≤ calE q
  · rw [ENNReal.ofReal_add hA (mul_nonneg hlam hδ0.le)] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h
  · rw [ENNReal.ofReal_of_nonpos (not_le.mp hA).le]
    exact bot_le

end WE10

open WE10 in
theorem solution (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (hE : energyMat ρ < ⊤) :
    ENNReal.ofReal (balancedBound (eprTrace false 1 () () ρ).toReal) ≤ EF ρ ∧
      ENNReal.ofReal (balancedBound (eprTrace false 1 () () ρ).toReal) ≤ ECinf ρ := by
  constructor
  · exact key (eprTrace false 1 () () ρ) (EF ρ)
      (fun q hq hq1 => (AdessoEoF.eq_9 ρ hρ hE q 1 hq hq1 le_rfl).1)
  · exact key (eprTrace false 1 () () ρ) (ECinf ρ)
      (fun q hq hq1 => (AdessoEoF.eq_9 ρ hρ hE q 1 hq hq1 le_rfl).2)
