-- Prove2me | Theorems.hex_15.hex_d1.Thm_JezernikReineke2026_G_bound_edge
-- name    : JezernikReineke2026.G_bound_edge
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:42.015584+00:00
-- url     : https://prove2.me/theorems/15d187f3-cfa8-597f-911a-e609ac915bcb
-- title:
--   Proposition 3.12 proof: the bound on G along the edge
-- statement:
--   For real d, r, u, w with d^2 + r^2 - 3dr = 1, u >= d - 3c and 3w/2 < d - 3c, where c = d - r - w: G = -u^2 + w(3u - w - 2r) <= 1 - c(4d - 9r + c).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, proof of Proposition 3.12

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem G_bound_edge (d r u w : ℝ) (hrel : d ^ 2 + r ^ 2 - 3 * d * r = 1)
    (hu : d - 3 * (d - r - w) ≤ u) (hvert : 3 * w / 2 < d - 3 * (d - r - w)) :
    -u ^ 2 + w * (3 * u - w - 2 * r) ≤ 1 - (d - r - w) * (4 * d - 9 * r + (d - r - w)) := by
  sorry

end JezernikReineke2026
