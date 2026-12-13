-- Prove2me | Theorems.hex_31.hex_fb.Thm_ElliottHalberstam_sum_inv_totient_multiples_le
-- name    : ElliottHalberstam.sum_inv_totient_multiples_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:46:31.326251+00:00
-- url     : https://prove2.me/theorems/31fb9e6a-0c58-5129-ad57-b2dfcf980de1
-- title:
--   Σ_{q ≤ Q, d | q} 1/φ(q) ≤ (1/φ(d)) Σ_{k ≤ Q} 1/φ(k)
-- statement:
--   For $d \ge 1$ and $Q \in \mathbb{N}$,
--   $$\sum_{\substack{1 \le q \le Q\\ d \mid q}}\frac{1}{\varphi(q)} \le \frac{1}{\varphi(d)}\sum_{k=1}^{Q}\frac{1}{\varphi(k)} .$$
--
--   _Role:_ used when interchanging the sum over moduli with the sum over conductors.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Conductor.lean#L61-L92

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.sum_inv_totient_multiples_le {d : ℕ} (hd : 0 < d) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q with d ∣ q, ((q.totient : ℝ))⁻¹ ≤
      ((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ := by sorry
