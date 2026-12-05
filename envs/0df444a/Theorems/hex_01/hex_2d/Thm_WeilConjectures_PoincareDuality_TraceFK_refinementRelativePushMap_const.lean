-- Prove2me | Theorems.hex_01.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativePushMap_const
-- name    : WeilConjectures.PoincareDuality.TraceFK.refinementRelativePushMap_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:23:06.646474+00:00
-- url     : https://prove2.me/theorems/012ddf15-6421-5675-a064-9a7584f1964b
-- title:
--   The refinement comparison on constant sheaves
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. On constant sheaves, the refinement comparison $p_*j'_!A\to(r\circ p)_*j_!A$ is induced by the identity of $A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8c.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKRefinementNormalizedIndependence
import Definitions.hex_19.hex_97.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativePush

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

local notation "PF" => smallEtalePushforward
variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (A : Ab.{1})
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.refinementRelativePushMap_const :
    refinementRelativePushMap j j' h p (const Y A) ≫
      (PF (r ≫ p)).map ((shriek j).map (constIso (j ≫ (r ≫ p)) A).hom) =
    (PF p).map ((shriek j').map (constIso (j' ≫ p) A).hom) ≫
      (PF p).map (normalizedRefinementSupportMap j j' h A) ≫
      (smallEtalePushforwardComp r p).hom.app ((shriek j).obj (const U A)) := by sorry
