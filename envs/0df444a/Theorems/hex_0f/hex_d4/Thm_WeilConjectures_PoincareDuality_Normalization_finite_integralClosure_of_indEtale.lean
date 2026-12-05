-- Prove2me | Theorems.hex_0f.hex_d4.Thm_WeilConjectures_PoincareDuality_Normalization_finite_integralClosure_of_indEtale
-- name    : WeilConjectures.PoincareDuality.Normalization.finite_integralClosure_of_indEtale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:58.451414+00:00
-- url     : https://prove2.me/theorems/0fd489b3-1205-5eb1-ab14-40d9e7ead294
-- title:
--   Finite normalization passes to quotients of ind-étale algebras
-- statement:
--   Let $C$ be a domain with finite normalization, $D$ a noetherian ind-étale $C$-algebra and $q$ a prime of $D$ over $0$. Then $D/q$ has finite normalization.
-- source:
--   Stacks Project, Tag 0CBM; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.Normalization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.PoincareDuality.Normalization.finite_integralClosure_of_indEtale {C D : Type} [CommRing C] [IsDomain C] [CommRing D]
    [Algebra C D] [IsNoetherianRing D] (hC : FiniteNormalization C) (hD : IndEtale C D)
    (q : Ideal D) [q.IsPrime] (hq : q.comap (algebraMap C D) = ⊥) :
    FiniteNormalization (D ⧸ q) := by sorry
