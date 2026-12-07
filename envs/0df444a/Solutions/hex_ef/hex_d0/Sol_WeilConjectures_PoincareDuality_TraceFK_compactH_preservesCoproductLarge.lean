-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.compactH_preservesCoproductLarge
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:12.355648+00:00
-- url     : https://prove2.me/submissions/ceed6f99-594a-44de-99d4-afbc828861e7

import Mathlib
import Definitions.hex_12.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproduct
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.compactH_preservesCoproductLarge`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.preservesSum from Definitions.hex_12.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproduct

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Limits.CoproductsFromFiniteFiltered
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private preservesSum from Definitions.hex_12.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproduct

set_option backward.isDefEq.respectTransparency.types false in

/-- Compactly supported cohomology preserves coproducts -/
theorem _root_.solution {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P] (q : ℕ)
    {I : Type 1} (G : I → SmallEtaleAbelianSheaf U) [HasCoproduct G] :
    PreservesColimit (Discrete.functor G) (compactH j q) := by
  let D := liftToFinsetObj (Discrete.functor G)
  let J := shriek j
  let H := Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) q
  let E := extFunctorObj.{1} (freeSheaf (Scheme.smallEtaleTopology P) (topEtale P)) q
  have : PreservesColimitsOfSize.{1,1} J := (shriekAdj j).leftAdjoint_preservesColimits
  have : IsIso (colimit.post (D ⋙ J) E) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (CohColim.bijective_colimit_post_topL (X := P) q (D ⋙ J))
  haveI : PreservesColimit (D ⋙ J) E := preservesColimit_of_isIso_post _ _
  haveI : PreservesColimit (D ⋙ J) H := preservesColimit_of_natIso _ (CurveTr.extH P q)
  haveI : PreservesColimit D (J ⋙ H) := inferInstance
  apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct G)
  exact (isColimitMapCoconeCofanMkEquiv _ _ _).symm (preservesSum (J ⋙ H) G)

end WeilConjectures.PoincareDuality.TraceFK
end

end
