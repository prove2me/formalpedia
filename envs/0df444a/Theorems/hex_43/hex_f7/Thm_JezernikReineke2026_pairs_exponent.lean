-- Prove2me | Theorems.hex_43.hex_f7.Thm_JezernikReineke2026_pairs_exponent
-- name    : JezernikReineke2026.pairs_exponent
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:55.987681+00:00
-- url     : https://prove2.me/theorems/43f745f8-f23c-5ffb-a79e-04de20e25b55
-- title:
--   Lemma 3.10 proof: the exponent identity
-- statement:
--   For integers d, r, u, w with d^2 + r^2 - 3dr = 1, a = u(2d - 2r - w), b = (d - u)(d - r) and c = (2r + w)(2d - 2r - w) + u(2r + w - u) + 2((d - r - w)(d - r) + (d - u) r): c - 2a - 4b = -u^2 + w(3u - w - 2r) - 2; and for w = 0, 2a + 4b = 4d(d - r).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, proof of Lemma 3.10

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem pairs_exponent (d r u w : ℤ) (hrel : d ^ 2 + r ^ 2 - 3 * d * r = 1) :
    ((2 * r + w) * (2 * d - 2 * r - w) + u * (2 * r + w - u) +
        2 * ((d - r - w) * (d - r) + (d - u) * r)) -
        2 * (u * (2 * d - 2 * r - w)) - 4 * ((d - u) * (d - r)) =
      -u ^ 2 + w * (3 * u - w - 2 * r) - 2 ∧
    2 * (u * (2 * d - 2 * r - 0)) + 4 * ((d - u) * (d - r)) = 4 * d * (d - r) := by
  sorry

end JezernikReineke2026
