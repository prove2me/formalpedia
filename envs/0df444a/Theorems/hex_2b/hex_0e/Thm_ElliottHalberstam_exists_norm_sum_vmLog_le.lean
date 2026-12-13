-- Prove2me | Theorems.hex_2b.hex_0e.Thm_ElliottHalberstam_exists_norm_sum_vmLog_le
-- name    : ElliottHalberstam.exists_norm_sum_vmLog_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:06:11.503715+00:00
-- url     : https://prove2.me/theorems/2b0e2518-712a-5e86-8f1b-56a1745a2674
-- title:
--   Character sums of Λ(log)^k under Siegel's theorem
-- statement:
--   Assume Siegel's theorem (`SiegelStatement`). Let $k \in \mathbb{N}$ and $A > 0$. Then there are $C > 0$ and $y_1$ such that for all $y \ge y_1$, all $q \ge 1$ with $q \le (\log y)^A$ and every non-principal character $\chi$ modulo $q$,
--   $$\Big|\sum_{1 \le n \le y}\chi(n)\Lambda(n)(\log n)^k\Big| \le C\,y\,\big((\log y)^{15/16}\big)^{k+1}.$$
--
--   _Role:_ the sharp-cutoff version of the smoothed estimate.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/UnsmoothedSums.lean#L109-L220

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.exists_norm_sum_vmLog_le (hS : SiegelStatement) (k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ y₁ : ℝ, ∀ y : ℝ, y₁ ≤ y → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q), χ ≠ 1 → (q : ℝ) ≤ Real.log y ^ A →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmLog k χ n‖
        ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by sorry
