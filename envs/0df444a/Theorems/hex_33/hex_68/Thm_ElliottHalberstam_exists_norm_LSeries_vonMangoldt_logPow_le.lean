-- Prove2me | Theorems.hex_33.hex_68.Thm_ElliottHalberstam_exists_norm_LSeries_vonMangoldt_logPow_le
-- name    : ElliottHalberstam.exists_norm_LSeries_vonMangoldt_logPow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:57:41.635637+00:00
-- url     : https://prove2.me/theorems/3368007c-e779-5b61-9669-e285e683fac6
-- title:
--   The Dirichlet series of Λχ(log)^k from bounds on L(s, χ)
-- statement:
--   For every $k$ there is $c \ge 1$ such that for every $q \ge 1$, Dirichlet character $\chi$ modulo $q$, $s$ with $\mathrm{Re}\,s > 1$, and $P \ge 1 \ge \delta > 0$: if $|L(s,\chi)| \ge \delta$ and $|\sum_n\chi(n)(\log n)^j n^{-s}| \le P^{j+1}$ for $j \le k+1$, then
--   $$\Big|\sum_n\Lambda(n)\chi(n)(\log n)^k n^{-s}\Big| \le c\,\Big(\frac{P^2}{\delta}\Big)^{k+1}.$$
--
--   _Role:_ converts upper and lower bounds for $L(s,\chi)$ into bounds for the series of $\Lambda\chi(\log)^k$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LogDerivBounds.lean#L150-L187

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.exists_norm_LSeries_vonMangoldt_logPow_le (k : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      ∀ P δ : ℝ, 1 ≤ P → 0 < δ → δ ≤ 1 → δ ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ →
      (∀ j ≤ k + 1,
        ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ P ^ (j + 1)) →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ c * (P ^ 2 / δ) ^ (k + 1) := by sorry
