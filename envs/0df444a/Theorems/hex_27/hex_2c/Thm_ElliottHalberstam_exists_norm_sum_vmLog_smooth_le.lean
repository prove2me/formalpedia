-- Prove2me | Theorems.hex_27.hex_2c.Thm_ElliottHalberstam_exists_norm_sum_vmLog_smooth_le
-- name    : ElliottHalberstam.exists_norm_sum_vmLog_smooth_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:05:22.689282+00:00
-- url     : https://prove2.me/theorems/272ca78d-9412-549a-9f50-084328201346
-- title:
--   Smoothed character sums of Λ(log)^k under Siegel's theorem
-- statement:
--   Assume Siegel's theorem (`SiegelStatement`: for each $\varepsilon > 0$ there is $c > 0$ with $|L(1,\chi)| \ge c\,q^{-\varepsilon}$ for every non-principal real character $\chi$ modulo $q$). Let $k \in \mathbb{N}$ and $A > 0$. Then there are $C > 0$ and $y_0$ such that for all $y \ge y_0$, all $q \ge 1$ with $q \le (\log y)^A$ and every non-principal character $\chi$ modulo $q$,
--   $$\Big|\sum_{1 \le n \le y}\chi(n)\Lambda(n)(\log n)^k\Big(1 - \frac ny\Big)\Big| \le C\,y\,\big((\log y)^{7/8}\big)^{k+1}.$$
--
--   _Role:_ the analytic heart of Siegel–Walfisz, obtained from the Perron bound.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SmoothedSums.lean#L57-L230

import Mathlib
import Definitions.hex_f8.hex_a4.Def_EH_SmoothedSums

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.exists_norm_sum_vmLog_smooth_le (hS : SiegelStatement) (k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q), χ ≠ 1 → (q : ℝ) ≤ Real.log y ^ A →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmLog k χ n * ((1 - n / y : ℝ) : ℂ)‖
        ≤ C * y * (Real.log y ^ (7 / 8 : ℝ)) ^ (k + 1) := by sorry
