-- Prove2me | Theorems.hex_27.hex_fa.Thm_Young_Hybrid_segment_bounds
-- name    : Young.Hybrid.segment_bounds
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:11.045572+00:00
-- url     : https://prove2.me/theorems/27fa8867-26a5-5201-a5e8-3f6b0e0ae8a1
-- title:
--   Along a segment whose endpoints have real parts in [c, infinity) and imaginary parts u v, the real part...
-- statement:
--   Along a segment whose endpoints have real parts in $[c, \infty )$ and imaginary parts $u ± v$, the real part stays $\ge  c$ and the imaginary part stays $\ge  |u| - |v|$ in size.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaDeriv`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaDeriv.lean#L121-L137

import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.segment_bounds {a b : ℂ} {c u v : ℝ} (ha : c ≤ a.re) (hb : c ≤ b.re)
    (hai : a.im = u + v) (hbi : b.im = u - v) {z : ℂ} (hz : z ∈ segment ℝ a b) :
    c ≤ z.re ∧ |u| - |v| ≤ |z.im| := by sorry
