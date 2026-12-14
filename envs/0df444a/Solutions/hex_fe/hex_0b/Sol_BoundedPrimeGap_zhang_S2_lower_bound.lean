-- Prove2me | solution 1 for BoundedPrimeGap.zhang_S2_lower_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:43:27.726588+00:00
-- url     : https://prove2.me/submissions/73c13ad5-0a74-46f9-bf5c-9b6a71ed1275
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Theorems.hex_65.hex_60.Thm_BoundedPrimeGap_zhang_S2_deviation_estimate

open Filter


open BoundedPrimeGap

noncomputable abbrev zhangS2theta {k : ℕ} (h : Fin k → ℕ) (R : ℕ)
    (lam : (Fin k → ℕ) → ℝ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc x (2 * x),
    (∑ i : Fin k, if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
      (zhangW h R lam n) ^ 2

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (R : ℕ) (lam : (Fin 3500000 → ℕ) → ℝ)
    (C κ2 : ℝ) (hC : 0 < C) (hκ2nonneg : 0 ≤ κ2) :
    ∀ᶠ x : ℕ in atTop,
      (722 : ℝ) / 181 * (3500000 : ℝ) / 3500361 * (1 - κ2) * zhangMainTerm x C
        ≤ (∑ n ∈ Finset.Ioc x (2 * x),
            (∑ i : Fin 3500000,
              if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
              (zhangW h R lam n) ^ 2) := by
  have hdev := zhang_S2_deviation_estimate hh R lam C κ2 hC hκ2nonneg
  filter_upwards [hdev] with x hx
  have hx' := hx
  rw [abs_le] at hx'
  change ((722 : ℝ) / 181 * (3500000 : ℝ) / 3500361 * (1 - κ2) * zhangMainTerm x C) ≤ zhangS2theta h R lam x
  nlinarith [hx'.1]

