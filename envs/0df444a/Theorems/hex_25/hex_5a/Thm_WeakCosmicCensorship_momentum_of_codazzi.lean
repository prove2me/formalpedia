-- Prove2me | Theorems.hex_25.hex_5a.Thm_WeakCosmicCensorship_momentum_of_codazzi
-- name    : WeakCosmicCensorship.momentum_of_codazzi
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:24:51.220225+00:00
-- url     : https://prove2.me/theorems/255adced-3158-5c1c-a466-226def8c5891
-- title:
--   Momentum constraint from the contracted Codazzi equation
-- statement:
--   Contracting the Codazzi equation once with the inverse induced metric, and using that the contracted ambient curvature vanishes in vacuum, gives the momentum constraint of the slice.
-- source:
--   Physlib gravitation branch, weak cosmic censorship development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem momentum_of_codazzi (g : MetricField) (ι n : Coords3 → Coords) (x : Coords3)
    (h k : Field3) (b : Fin 3)
    (hCodazzi : ∀ a c : Fin 3,
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * n x D)
        = covDeriv3 h k a b c x - covDeriv3 h k b a c x)
    (hvac : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * n x D)) = 0)
    (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a)
    (htrace : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x)
        = pd3 b (fun y => tr3 h k y) x) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x)
      - pd3 b (fun y => tr3 h k y) x = 0 :=
  sorry
end WeakCosmicCensorship
