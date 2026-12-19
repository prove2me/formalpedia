-- Prove2me | Theorems.hex_2b.hex_57.Thm_ATG_no_saving
-- name    : ATG.no_saving
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-13T00:33:15.539859+00:00
-- url     : https://prove2.me/theorems/2b57e573-5e0a-531b-9e72-f19504ce8b8c
-- title:
--   Corollary 1.2 — lower bound per copy
-- statement:
--   Corollary 1.2 (lower bound per copy): if Y^{tensor n}=Z_n+G_n+L_n with b_n/q_n->0 and relative norm error eps_n->0, and the two-error bound of Theorem 1.1 applies per copy, then liminf_n P(Z_n)/n >= w(Y). In particular, sharing n bits among the vertices of a unit equilateral triangle needs >= 3n/2 - o(n) wire bits in some summand. The spectral framework is abstracted (campaign seed).
-- source:
--   https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex

import Mathlib
import Definitions.hex_d3.hex_bc.Def_ATG_Core

namespace ATG
open Filter Topology
theorem no_saving (w_Y diamS DeltaS : ℝ) (D_Y : ℕ) (P_Z : ℕ → ℝ) (b q : ℕ → ℕ) (ε : ℕ → ℝ)
    (hD : 0 < D_Y) (hq : ∀ n, 1 ≤ q n) (hε : ∀ n, 0 ≤ ε n)
    (hbq : Tendsto (fun n => (b n : ℝ) / (q n : ℝ)) atTop (𝓝 0))
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ n, let α := log2 (1 + 3 * ε n); let β := (b n : ℝ) / ((b n : ℝ) + (q n : ℝ));
      α + β < 1 → (1 - α - β) * ((n : ℝ) * w_Y - P_Z n) ≤ (α + β) * diamS * log2 ((D_Y : ℝ) ^ n) + DeltaS * log2 3) :
    Filter.liminf (fun n => P_Z n / (n : ℝ)) atTop ≥ w_Y := by sorry
end ATG
