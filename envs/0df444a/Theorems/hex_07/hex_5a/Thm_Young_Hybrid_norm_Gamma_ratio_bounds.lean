-- Prove2me | Theorems.hex_07.hex_5a.Thm_Young_Hybrid_norm_Gamma_ratio_bounds
-- name    : Young.Hybrid.norm_Gamma_ratio_bounds
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:45.409714+00:00
-- url     : https://prove2.me/theorems/075a381c-c128-58e8-bf49-61465f6802e1
-- title:
--   Two-sided bound for log |Gamma(a + ib)| - log |Gamma(a' + ib)| on a strip delta <= a' <= a <= A
-- statement:
--   Two-sided bound for $log |Γ(a + ib)| - log |Γ(a' + ib)|$ on a strip $\delta  \le  a' \le  a \le  A$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L619-L659

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_Gamma_ratio_bounds {δ A : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a a' b : ℝ}
    (ha' : δ ≤ a') (haa : a' ≤ a) (haA : a ≤ A) :
    let K := 1 / (2 * δ) + (1 / δ ^ 3 + 1 / δ ^ 2) / 3 + Real.log (A + 1) + Real.log (2 / δ)
    ‖Complex.Gamma (a' + b * Complex.I)‖ * (Real.exp (-(K * (a - a'))) *
        (1 + |b|) ^ (a - a')) ≤ ‖Complex.Gamma (a + b * Complex.I)‖ ∧
      ‖Complex.Gamma (a + b * Complex.I)‖ ≤
        ‖Complex.Gamma (a' + b * Complex.I)‖ * (Real.exp (K * (a - a')) * (1 + |b|) ^ (a - a')) := by sorry
