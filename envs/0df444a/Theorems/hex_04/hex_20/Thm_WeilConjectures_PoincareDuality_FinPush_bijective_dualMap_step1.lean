-- Prove2me | Theorems.hex_04.hex_20.Thm_WeilConjectures_PoincareDuality_FinPush_bijective_dualMap_step1
-- name    : WeilConjectures.PoincareDuality.FinPush.bijective_dualMap_step1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T17:55:07.472356+00:00
-- url     : https://prove2.me/theorems/0420d569-c749-5b2e-a3ff-857783b984dc
-- title:
--   Duality transported along a finite map
-- statement:
--   For a finite $f:X''\to X$, étale and finite over $U$, the duality map for $f'_*F$ on $X$ is bijective iff the duality map for $F$ on $X''$ (with the induced trace) is.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_0f.hex_16.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy3
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FinPush
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.PoincareDuality.FinPush.shriek_pfl
variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

theorem WeilConjectures.PoincareDuality.FinPush.bijective_dualMap_step1 (d : ℕ)
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (r s : ℕ) (h : r + s = 2 * d)
    (hF : Function.Bijective
      (dualMap ℓ (pullback.fst f i) d (trStep1 ℓ i f e (2 * d) Tr) ((Tφ i f).obj F) r s h)) :
    Function.Bijective
      (dualMap ℓ i d Tr ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F) r s h) := by sorry
