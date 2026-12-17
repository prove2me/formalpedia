-- Prove2me | solution 1 for Sublemma.MO.mo_104399
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:11.397721+00:00
-- url     : https://prove2.me/submissions/4fa6bce8-d7e0-447f-928d-c4a4ceab7b49

import Mathlib

set_option autoImplicit false

namespace OMA.P104399

lemma dvd_fact (p : ℕ) (hp : p.Prime) (n : ℕ) : p ^ (n / p) ∣ n.factorial := by
  have := Fact.mk hp
  have h1 : (p * (n / p)).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (Nat.mul_div_le n p)
  refine dvd_trans ?_ h1
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), padicValNat_factorial_mul]
  omega

end OMA.P104399

theorem solution : ∀ (p : ℕ) [Fact p.Prime],
    ∃ s : ℚ_[p], HasSum (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) s := by
  intro p hpf
  have hp : p.Prime := hpf.out
  refine ⟨_, (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum⟩
  rw [Nat.cofinite_eq_atTop]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : Filter.Tendsto (fun n : ℕ => ((p : ℝ) ^ (-(((n / p : ℕ)) : ℤ)))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => n / p) Filter.atTop Filter.atTop :=
      Nat.tendsto_div_const_atTop hp.ne_zero
    have h2 : Filter.Tendsto (fun m : ℕ => ((p : ℝ) ^ (-(m : ℤ)))) Filter.atTop (nhds 0) := by
      have : ∀ m : ℕ, ((p : ℝ) ^ (-(m : ℤ))) = ((p : ℝ)⁻¹) ^ m := by
        intro m; rw [zpow_neg, zpow_natCast, inv_pow]
      simp_rw [this]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    exact h2.comp h1
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have := (Padic.norm_int_le_pow_iff_dvd (n.factorial : ℤ) (n / p)).2
    (by exact_mod_cast OMA.P104399.dvd_fact p hp n)
  simpa using this
