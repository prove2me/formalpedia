-- Prove2me | Theorems.hex_09.hex_6d.Thm_ElliottHalberstam_re_LSeries_logMul_two
-- name    : ElliottHalberstam.re_LSeries_logMul_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:58:21.92688+00:00
-- url     : https://prove2.me/theorems/096d1eb1-ec10-5da5-81e2-d2c997954e5e
-- title:
--   Real part of Σ (log n)^m a(n) n^{−2} for a ≥ 0
-- statement:
--   Let $a : \mathbb{N} \to \mathbb{R}$ be non-negative with abscissa of absolute convergence at most $1$, and $m \in \mathbb{N}$. Then
--   $$\mathrm{Re}\sum_{n\ge1}(\log n)^m\,a(n)\,n^{-2} \ge 0,$$
--   and for $m = 0$ the real part is at least $a(1)$.
--
--   _Role:_ positivity input to Estermann's inequality.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/EstermannCore.lean#L35-L70

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology Nat
open ElliottHalberstam

theorem ElliottHalberstam.re_LSeries_logMul_two {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (habs : abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 1) (n : ℕ) :
    0 ≤ (LSeries (logMul^[n] (fun n ↦ (a n : ℂ))) 2).re ∧
      (n = 0 → a 1 ≤ (LSeries (logMul^[n] (fun n ↦ (a n : ℂ))) 2).re) := by sorry
