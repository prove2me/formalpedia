-- Prove2me | Theorems.hex_44.hex_a3.Thm_ElliottHalberstam_half_le_norm_add_mul_I
-- name    : ElliottHalberstam.half_le_norm_add_mul_I
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:00:04.139183+00:00
-- url     : https://prove2.me/theorems/44a34a37-f709-5814-a4d5-6ca2236d48a8
-- title:
--   A lower bound for |c + 2πiξ|
-- statement:
--   For real $c \ge 1$ and $\xi \in \mathbb{R}$,
--   $$|c + 2\pi i\xi| \ge \frac{1 + |\xi|}{2}.$$
--
--   _Role:_ an elementary estimate used to bound the Perron kernel.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PerronKernel.lean#L90-L101

import Mathlib
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.half_le_norm_add_mul_I {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    (1 + |ξ|) / 2 ≤ ‖(c : ℂ) + 2 * π * ξ * I‖ := by sorry
