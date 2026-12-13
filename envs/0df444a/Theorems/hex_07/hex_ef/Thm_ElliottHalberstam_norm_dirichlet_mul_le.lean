-- Prove2me | Theorems.hex_07.hex_ef.Thm_ElliottHalberstam_norm_dirichlet_mul_le
-- name    : ElliottHalberstam.norm_dirichlet_mul_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:33:19.823003+00:00
-- url     : https://prove2.me/theorems/07ef8ba2-2afc-5dfe-ba9d-f8d7e8aa6027
-- title:
--   The Dirichlet kernel bound |Σ_{k < K} e(kβ)| · 2‖β‖ ≤ 1
-- statement:
--   For $K \in \mathbb{N}$ and real $\beta$,
--   $$\Big|\sum_{k=0}^{K-1} e(k\beta)\Big| \cdot 2\|\beta\| \le 1,$$
--   where $e(x) = e^{2\pi i x}$ and $\|\beta\|$ is the distance to the nearest integer.
--
--   _Role:_ bounds the off-diagonal terms in the proof of the large sieve inequality.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L95-L106

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.norm_dirichlet_mul_le (K : ℕ) (β : ℝ) :
    ‖∑ k ∈ range K, eC (k * β)‖ * (2 * distInt β) ≤ 1 := by sorry
