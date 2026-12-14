-- Prove2me | solution 1 for BoundedPrimeGap.zhang_theta_gain
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:45:37.821722+00:00
-- url     : https://prove2.me/submissions/f03fd281-6877-4313-9c8c-52f4c7fa0bce
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Theorems.hex_1d.hex_44.Thm_BoundedPrimeGap_zhang_sieve_main_terms
import Theorems.hex_ba.hex_6d.Thm_BoundedPrimeGap_zhang_gain_positive

open Filter


open BoundedPrimeGap

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∀ᶠ x : ℕ in atTop,
      ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
        Real.log (3 * (x : ℝ)) *
            (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2)
          <
        (∑ n ∈ Finset.Ioc x (2 * x),
          (∑ i : Fin 3500000,
            if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
              (zhangW h R lam n) ^ 2) := by
  filter_upwards [zhang_sieve_main_terms hh, eventually_ge_atTop (2 : ℕ)] with x hmain hx2
  rcases hmain with ⟨R, lam, C, hC, κ1, hκ1nonneg, hκ1, κ2, hκ2nonneg, hκ2, hS1, hS2⟩
  refine ⟨R, lam, ?_⟩
  have hgain := zhang_gain_positive κ1 κ2 hκ1 hκ2
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hP : 0 < C * (x : ℝ) * (Real.log (x : ℝ)) ^ (3500000 + 2 * 180 + 1) :=
    mul_pos (mul_pos hC hxpos) (pow_pos hlog _)
  have hdiff : 0 <
      (((722 : ℝ) / 181 * (3500000 : ℝ) / 3500361 * (1 - κ2)) -
       ((1168 : ℝ) / 293 * (1 + κ1))) *
        (C * (x : ℝ) * (Real.log (x : ℝ)) ^ (3500000 + 2 * 180 + 1)) :=
    mul_pos hgain hP
  nlinarith

