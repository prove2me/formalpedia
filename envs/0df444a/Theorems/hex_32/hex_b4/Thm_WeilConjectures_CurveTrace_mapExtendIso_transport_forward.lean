-- Prove2me | Theorems.hex_32.hex_b4.Thm_WeilConjectures_CurveTrace_mapExtendIso_transport_forward
-- name    : WeilConjectures.CurveTrace.mapExtendIso_transport_forward
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:04:47.923765+00:00
-- url     : https://prove2.me/theorems/32b4ec86-eb67-5806-b13d-e6badf42daf8
-- title:
--   Extension by zero is compatible with transport along isomorphisms
-- statement:
--   Transporting a map of $\mathbb N$-indexed complexes along given isomorphisms and then extending by zero to $\mathbb Z$ agrees with extending first and applying the functor $V$ to the extended map.
-- source:
--   Auxiliary lemma of this formalization (homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B : Type*} [Category* A] [Category* B]
  [Preadditive A] [Preadditive B] [HasZeroObject A] [HasZeroObject B]
  (V : A ⥤ B) [V.Additive] {K L : CochainComplex A ℕ} {K' L' : CochainComplex B ℕ}
  (eK : K' ≅ (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)
  (eL : L' ≅ (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj L)
  (a : K ⟶ L) (b : K' ⟶ L')
  (h : b ≫ eL.hom = eK.hom ≫ (V.mapHomologicalComplex (ComplexShape.up ℕ)).map a)
  {P Q : CochainComplex B ℤ}
  (iK : P ≅ K'.extend ComplexShape.embeddingUpNat)
  (iL : Q ≅ L'.extend ComplexShape.embeddingUpNat)
  (v : P ⟶ Q)
  (hv : v ≫ iL.hom = iK.hom ≫ extendMap b ComplexShape.embeddingUpNat)
include h hv

theorem WeilConjectures.CurveTrace.mapExtendIso_transport_forward :
    v ≫ (iL ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eL ≪≫
      (mapExtendIso V L).symm).hom =
    (iK ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eK ≪≫
      (mapExtendIso V K).symm).hom ≫
        (V.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendMap a ComplexShape.embeddingUpNat) := by sorry
