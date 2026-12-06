-- Prove2me | Theorems.hex_2d.hex_cb.Thm_WeilConjectures_CurveTrace_homComplexHomologyMap_cocycle
-- name    : WeilConjectures.CurveTrace.homComplexHomologyMap_cocycle
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:42:10.989901+00:00
-- url     : https://prove2.me/theorems/2dcb8580-5ede-5a5e-b8b2-0183f6f43958
-- title:
--   A map of Hom complexes sending a cocycle to a cocycle sends its class to the class
-- statement:
--   Let $K,L$ and $K',L'$ be cochain complexes over preadditive categories, $f:\operatorname{Hom}^\bullet(K,L)\to\operatorname{Hom}^\bullet(K',L')$ a map of complexes, $z$ a cocycle of degree $q$ of $\operatorname{Hom}^\bullet(K,L)$ and $w$ one of $\operatorname{Hom}^\bullet(K',L')$ with $f(z)=w$. Then the map induced by $f$ on cohomology of degree $q$ sends the class of $z$ to the class of $w$ (through the identifications `homologyAddEquiv`).
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u u'
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]
  {K L : CochainComplex C ℤ} {K' L' : CochainComplex D ℤ}
  (f : HomComplex K L ⟶ HomComplex K' L') (q : ℤ)
  (z : Cocycle K L q) (w : Cocycle K' L' q)
  (hf : (f.f q).hom z.1 = w.1)
include hf

theorem WeilConjectures.CurveTrace.homComplexHomologyMap_cocycle :
    homologyAddEquiv K' L' q
        (HomologicalComplex.homologyMap f q ((homologyAddEquiv K L q).symm (.mk z))) =
      CohomologyClass.mk w := by sorry
