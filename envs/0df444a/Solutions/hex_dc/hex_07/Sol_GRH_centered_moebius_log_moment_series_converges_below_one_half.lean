-- Prove2me | solution 1 for GRH.centered_moebius_log_moment_series_converges_below_one_half
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T09:31:25.12415+00:00
-- url     : https://prove2.me/submissions/11fd20b7-24da-42c9-824d-a87257ef0a03
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b2.hex_2b.Thm_GRH_centered_moebius_moment_series_iff_its_square_order_subseries
import Theorems.hex_52.hex_e6.Thm_GRH_centered_moebius_square_moment_subseries_converges_below_one_half

open GRH.LogMoments

theorem solution :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0 < t → t < 1/2 →
      Summable (fun k : ℕ => moment q a k * t^k / (k.factorial : ℝ)) := by
  exact GRH.centered_moebius_moment_series_iff_its_square_order_subseries.2
    GRH.centered_moebius_square_moment_subseries_converges_below_one_half
