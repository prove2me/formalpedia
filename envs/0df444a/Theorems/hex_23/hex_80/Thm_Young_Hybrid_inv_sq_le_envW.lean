-- Prove2me | Theorems.hex_23.hex_80.Thm_Young_Hybrid_inv_sq_le_envW
-- name    : Young.Hybrid.inv_sq_le_envW
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:33.057416+00:00
-- url     : https://prove2.me/theorems/23805afb-e03b-51aa-863e-0f3ded385824
-- title:
--   On |t - ceta| < 2T, (1 + |eta|)^{-2} <= 4 (1 + |t|/s)^{-2} when 4T <= s and c <= s
-- statement:
--   On $|t - c\eta | < 2T$, $(1 + |\eta |)^{-2} \le  4 (1 + |t|/s)^{-2}$ when $4T \le  s$ and $c \le  s$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Averaging`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Averaging.lean#L117-L134

import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Mathlib

open Finset MeasureTheory Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.inv_sq_le_envW {T c s : ℝ} (hc : 0 < c) (hs4 : 4 * T ≤ s) (hsc : c ≤ s) {t η : ℝ}
    (h : |t - c * η| < 2 * T) : ((1 + |η|) ^ 2)⁻¹ ≤ 4 * envW s t := by sorry
