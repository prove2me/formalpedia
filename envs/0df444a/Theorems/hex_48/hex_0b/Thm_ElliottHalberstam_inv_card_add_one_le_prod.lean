-- Prove2me | Theorems.hex_48.hex_0b.Thm_ElliottHalberstam_inv_card_add_one_le_prod
-- name    : ElliottHalberstam.inv_card_add_one_le_prod
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:28:51.892602+00:00
-- url     : https://prove2.me/theorems/480b04e5-0a64-5c04-bd42-870afe5672ee
-- title:
--   ∏ (1 − 1/p) over k distinct integers p ≥ 2 is at least 1/(k + 1)
-- statement:
--   Let $S$ be a finite set of natural numbers, all at least $2$. Then
--   $$\frac{1}{|S| + 1} \le \prod_{p \in S} \Big(1 - \frac1p\Big).$$
--
--   _Role:_ gives the lower bound $\varphi(q)/q \ge 1/(\omega(q)+1)$ used to compare $q$ with $\varphi(q)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DivisorBounds.lean#L89-L116

import Mathlib

open Finset

theorem ElliottHalberstam.inv_card_add_one_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ((#S : ℝ) + 1)⁻¹ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by sorry
