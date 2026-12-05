-- Prove2me | Theorems.hex_3c.hex_e8.Thm_WeilConjectures_PoincareDuality_TraceFK_finiteLeray_comp
-- name    : WeilConjectures.PoincareDuality.TraceFK.finiteLeray_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:07:30.944918+00:00
-- url     : https://prove2.me/theorems/3ce8acd6-6af9-5587-ab07-f287f170f4fa
-- title:
--   Cohomology along composite finite maps
-- statement:
--   For finite $f$, $g$, the identification $H^n(X,G)\cong H^n(Z,(g\circ f)_*G)$ is the composite of those for $f$ and $g$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open FiniteFields.Etale WeilConjectures.Etale
local notation "PF" => smallEtalePushforward
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.finiteLeray_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite f] [IsFinite g] (G : SmallEtaleAbelianSheaf X) (n : ℕ)
    (z : ((PF g).obj ((PF f).obj G)).H n) :
    HFiniteEquiv (f ≫ g) G n
        (Sheaf.H.map ((smallEtalePushforwardComp f g).hom.app G) n z) =
      HFiniteEquiv f G n (HFiniteEquiv g ((PF f).obj G) n z) := by sorry
