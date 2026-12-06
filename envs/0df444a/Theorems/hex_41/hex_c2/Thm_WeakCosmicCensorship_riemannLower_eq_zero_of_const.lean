-- Prove2me | Theorems.hex_41.hex_c2.Thm_WeakCosmicCensorship_riemannLower_eq_zero_of_const
-- name    : WeakCosmicCensorship.riemannLower_eq_zero_of_const
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:27:43.52859+00:00
-- url     : https://prove2.me/theorems/41c2a546-6237-560b-94af-332cc882d0ed
-- title:
--   Flatness of a constant metric, lowered form
-- statement:
--   The Riemann tensor lowered with a constant metric vanishes identically.
-- source:
--   Physlib gravitation branch, weak cosmic censorship development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The lowered Riemann tensor of a metric that does not vary with the point vanishes. -/
theorem riemannLower_eq_zero_of_const (G : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) (x : Coords) :
    riemannLower (fun _ => G) a b c d x = 0 := by
  sorry
end WeakCosmicCensorship
