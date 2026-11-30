-- Prove2me | Theorems.hex_0d.hex_4b.Thm_Scott1980_Neighborhood_Exercise717_gMap_isComputable
-- name    : Scott1980.Neighborhood.Exercise717.gMap_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:26:21.001363+00:00
-- url     : https://prove2.me/theorems/0d4be7bb-dcaa-59a3-8d1e-8aa9e76fd8b2
-- title:
--   Exercise717: g Map is Computable
-- statement:
--   **Exercise 7.17 (Part 2) (Scott 1981, PRG-19).** If `E` is effectively given (presentation `Q`) and
--   `u : D → E`, `v : E × E → E` are computable, then the unique strict catamorphism `g : D^§ → E`
--   (`gMap`) is computable.
--
--   The index relation `Xₙ g Yₘ = GRel u v (Vₙ)(Yₘ)` is realised as the recursively-enumerable existential
--   `∃ cert, gEval⟨n,cert⟩.ok = 1 ∧ Y_{cert.out} = Yₘ` over the primitive-recursive certificate evaluator
--   `gEval`. Soundness (`gEval_sound`) and completeness (`gEval_complete`) of the certificate give the
--   equivalence; the deciders `fe`/`fU`/`fV` are read off `Q.eq_computable` and the r.e. relations of
--   `u`/`v`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L601-L655
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L601-L655

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}

theorem Scott1980.Neighborhood.Exercise717.gMap_isComputable (hD : ∀ X, D.mem X → X.Nonempty)
    (P : ComputablePresentation D) (Q : ComputablePresentation E)
    (hu : IsComputableMap P Q u)
    (hv : IsComputableMap (prodPresentation Q Q) Q v) :
    IsComputableMap (dsharpPresentation P hD) Q (gMap u v hD) := by sorry
