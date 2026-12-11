-- Prove2me | Theorems.hex_47.hex_de.Thm_RechtReSharp_quadratic_min_on_interval_pos
-- name    : RechtReSharp.quadratic_min_on_interval_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:37:08.169497+00:00
-- url     : https://prove2.me/theorems/47de5492-8499-5a52-a1ea-a1307f6021bf
-- title:
--   Quadratic min on interval pos: Universal interval positivity for Q(t) = 1 - t + c t^2 on [0, x] when x < 2 and Q(x) > 0:
-- statement:
--   Universal interval positivity for Q(t) = 1 - t + c t^2 on [0, x] when x < 2 and Q(x) > 0:
--       either Q is decreasing on [0, x] (if 2 c x <= 1), or 4 c > 1 so Q > 0 on all of R.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReSharp.quadratic_min_on_interval_pos` from `src/lean/RechtReSharpThreshold.lean` (`ARR-2026-00KMYD0W1K9MWAVD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sharp Boolean-Harmonic Threshold n >= csc^2(pi/(2m)), Chebyshev Measure Rigidity, and Neumann-Laplacian Poincare Bounds for the Noncommutative AM--GM Inequa", AIRR.SCIENCE record ARR-2026-00KMYD0W1K9MWAVD, https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/ — src/lean/RechtReSharpThreshold.lean#L365-L420

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem RechtReSharp.quadratic_min_on_interval_pos (c_num c_den x_num x_den : Int)
    (hcd : 0 < c_den) (hxd : 0 < x_den) (hcn : 0 <= c_num)
    (hx_lt_2 : x_num < 2 * x_den)
    (h_at_end : 0 < c_den * x_den * x_den - c_den * x_num * x_den + c_num * x_num * x_num) :
    forall t_num : Int, 0 <= t_num -> t_num <= x_num ->
      0 < c_den * x_den * x_den - c_den * t_num * x_den + c_num * t_num * t_num := by sorry
