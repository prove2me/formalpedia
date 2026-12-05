-- Prove2me | solution 1 for WeilConjectures.CurveTrace.mapExtendIso_transformation
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:44.899423+00:00
-- url     : https://prove2.me/submissions/8c997a48-b9bb-48f0-81b7-1cdcdf13b1f4

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.mapExtendIso_transformation`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] {F G : C ⥤ D} [F.Additive] [G.Additive]
  (a : F ⟶ G) (K : CochainComplex C ℕ)

/-- Extension of complexes from $\mathbb N$ to $\mathbb Z$ is natural in the functor -/
theorem _root_.solution :
    (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingUpNat) ≫ (mapExtendIso G K).hom =
      (mapExtendIso F K).hom ≫ extendMap
        ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℕ)).app K) ComplexShape.embeddingUpNat := by
  ext i : 1
  cases i with
  | ofNat i =>
    simp only [comp_f, NatTrans.mapHomologicalComplex_app_f, mapExtendIso,
      Hom.isoOfComponents_hom_f, mapExtendComponent, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom]
    rw [extendMap_f ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℕ)).app K)
      ComplexShape.embeddingUpNat (i := i) (by rfl)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatTrans.mapHomologicalComplex_app_f]
    rw [← Category.assoc, ← a.naturality]
    simp only [Category.assoc]
  | negSucc i =>
    exact (F.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc i)
      (by intro n; simp))).eq_of_src _ _

end WeilConjectures.CurveTrace
end

end
