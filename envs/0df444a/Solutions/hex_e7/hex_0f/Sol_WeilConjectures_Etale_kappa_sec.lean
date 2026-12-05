-- Prove2me | solution 1 for WeilConjectures.Etale.kappa_sec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:44.193258+00:00
-- url     : https://prove2.me/submissions/dca49012-4863-4ea2-b899-019c049f2a47

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale
import Theorems.hex_bb.hex_9a.Thm_WeilConjectures_Etale_restrIdIso_eq_site

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.kappa_sec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {U X Y P : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X)
  (p : P ⟶ U) (j' : P ⟶ Y) [Etale j'] (H : IsPullback p j' j f)

theorem restrCart_inv_app (G : SmallEtaleAbelianSheaf Y) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restrCartesianPushforwardIso j f p j' H).inv.app G).hom.app W =
      G.obj.map ((shriekCartesianSiteIso j f p j' H).inv.app W.unop).op := rfl

theorem restr_map_app {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restr j).map φ).hom.app W = φ.hom.app (op ((etaleMap j).obj W.unop)) := rfl

end

variable {U X Y₁ Y₂ P₁ P₂ : Scheme.{0}}
  {j : U ⟶ X}
  [Etale j]
  {j₂ : P₂ ⟶ Y₂}
  [Etale j₂]
  {j₁ : P₁ ⟶ Y₁}
  [Etale j₁]

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso restrCart_inv_app restr_map_app)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

private theorem restrAdj_counit_sec {A B : Scheme.{0}} (q : A ⟶ B) [IsOpenImmersion q]
    (F : SmallEtaleAbelianSheaf A) (V : A.Etale) :
    ((restrAdj q).counit.app F).hom.app (Opposite.op V) =
      F.obj.map ((etaleMapAdj q).unit.app V).op := rfl

/-- Restriction exchange for the square $(1,s,sk,k)$ with $k$ open and closed -/
theorem _root_.solution {M X Q : Scheme.{0}} (s : M ⟶ X) (k : X ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k]
    (H : IsPullback (𝟙 M) s (s ≫ k) k) (G : SmallEtaleAbelianSheaf M) :
    (restrCartesianPushforwardIso k (s ≫ k) s (𝟙 M) H.flip).inv.app G ≫
        (restr k).map ((smallEtalePushforwardComp s k).inv.app G) ≫
        (ShriekFin.rho k).hom.app ((smallEtalePushforward s).obj G) =
      (smallEtalePushforward s).map ((restrIdIso M).hom.app G) := by
  rw [restrIdIso_eq_site]
  ext W : 3
  obtain ⟨W⟩ := W
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, restrCart_inv_app, restr_map_app,
    WeilConjectures.Etale.push_map_app, ShriekFin.rho, asIso_hom, restrAdj_counit_sec]
  rw [smallEtalePushforwardComp_inv_app_app]
  simp [Functor.sheafPushforwardContinuousIso, etaleMapIdIso]
  change G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _ = G.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  apply pullback.hom_ext
  · simp [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso]
    rw [ShriekFin.bcMap_left]
    erw [pullback.lift_fst_assoc, Category.assoc, ShriekFin.etaleUnit_left, pullback.lift_fst, Category.comp_id]
  · simp [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso]
    rw [ShriekFin.bcMap_left]
    simp

end WeilConjectures.Etale
end

end
