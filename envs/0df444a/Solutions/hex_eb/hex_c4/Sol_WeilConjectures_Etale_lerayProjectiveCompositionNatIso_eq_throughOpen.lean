-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_eq_throughOpen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:49:50.414468+00:00
-- url     : https://prove2.me/submissions/18c277e4-95f9-4b1c-9dc1-9f94e9e20f2d

import Mathlib
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
import Theorems.hex_58.hex_35.Thm_WeilConjectures_Etale_cTr_lerayProjectiveCompositionNatIso_corner
import Theorems.hex_3e.hex_4c.Thm_WeilConjectures_Etale_lerayDominatedNatIso_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_eq_throughOpen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayProjectiveCompositionNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The Leray composition read on the model itself -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (b : P ⟶ Q) [IsProper b]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] [QuasiCompact i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType ((b ≫ q) ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hbq : LocallyProjective K (b ≫ q)) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hb : LocallyProjective K b) (h : j ≫ (b ≫ q) = ((i ≫ r) ≫ k) ≫ q)
    (t : M ⟶ P) [IsOpenImmersion t] (Ht : IsPullback t r b k) (hit : i ≫ t = j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j (b ≫ q) k q i r hbq hq hr h E hE =
      eqToIso (by rw [lerayShriekAb_congr' hit.symm]) ≪≫ lerayThroughOpenIso t r b hb k Ht i q E hE := by
  have h1 : LocallyProjective K (𝟙 P) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K ((b ≫ q) ≫ w) (𝟙 P)
  have Hu : IsPullback j (𝟙 X) (𝟙 P) j := IsPullback.of_vert_isIso ⟨by simp⟩
  have hub : j ≫ b = (i ≫ r) ≫ k := by rw [← hit, Category.assoc, Ht.w, Category.assoc]
  rw [cTr.lerayProjectiveCompositionNatIso_corner w j (b ≫ q) k q i r hbq hq hr h j (𝟙 P) b
      (Category.comp_id j) hub (Category.id_comp _) Hu h1 hb t Ht hit E hE,
    lerayDominatedNatIso_id j (b ≫ q) h1 Hu E hE, ← Iso.trans_assoc]
  refine congrArg (fun e => e ≪≫ lerayThroughOpenIso t r b hb k Ht i q E hE) ?_
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans]

end WeilConjectures.Etale
end

end
