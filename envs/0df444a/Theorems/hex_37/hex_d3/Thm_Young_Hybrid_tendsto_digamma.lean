-- Prove2me | Theorems.hex_37.hex_d3.Thm_Young_Hybrid_tendsto_digamma
-- name    : Young.Hybrid.tendsto_digamma
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:20.19784+00:00
-- url     : https://prove2.me/theorems/37d359df-1da3-5b84-addd-f0aa51ad9d95
-- title:
--   Gauss's limit
-- statement:
--   **Gauss's limit** for the digamma function: $log n - \sum _{j \le  n} 1/(s + j) \to  \psi (s)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L230-L244

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.tendsto_digamma {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (s + j)) atTop
      (𝓝 (Complex.digamma s)) := by sorry
