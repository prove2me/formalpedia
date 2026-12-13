-- Prove2me | Theorems.hex_10.hex_a9.Thm_ElliottHalberstam_LFunction_eq_stripSeries
-- name    : ElliottHalberstam.LFunction_eq_stripSeries
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:59:13.76434+00:00
-- url     : https://prove2.me/theorems/10a97c28-a874-58a3-a6b1-7e29ebf70fd9
-- title:
--   Periodic L-functions in the half plane Re s > 0
-- statement:
--   Let $\Phi : \mathbb{Z}/q \to \mathbb{C}$ satisfy $\sum_i \Phi(i) = 0$ and $|\Phi(i)| \le 1$. For $\operatorname{Re} s > 0$ the L-function of $\Phi$ is given by the convergent series
--   $$L(s, \Phi) = \sum_{n=1}^{\infty} S(n)\big(n^{-s} - (n+1)^{-s}\big),$$
--   where $S(n) = \sum_{m=1}^{n}\Phi(m)$ is the partial sum of the periodic coefficients (`periodicSum`).
--
--   _Role:_ an explicit formula for $L(s,\Phi)$ inside the critical strip, used to bound it.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionStrip.lean#L168-L182

import Mathlib
import Definitions.hex_64.hex_4b.Def_EH_LFunctionStrip

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.LFunction_eq_stripSeries (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : ZMod.LFunction Φ s = stripSeries Φ s := by sorry
