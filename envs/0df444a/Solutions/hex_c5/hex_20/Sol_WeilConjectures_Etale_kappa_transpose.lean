-- Prove2me | solution 1 for WeilConjectures.Etale.kappa_transpose
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:45.566159+00:00
-- url     : https://prove2.me/submissions/0bb9eea0-3325-4297-be30-388ffb10befd

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.kappa_transpose`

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

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
open private smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Site
variable {X : Scheme.{0}}

theorem baseChangeId_hom_left (V : SmallEtaleSite X) :
    ((smallEtaleBaseChangeIdIso X).hom.app V).left = pullback.fst V.hom (𝟙 X) := by
  simp only [smallEtaleBaseChangeIdIso, Functor.fullyFaithfulCancelRight_hom_app]
  have h := congrArg (fun φ => φ.left) ((Scheme.Etale.forget X).map_preimage
    ((MorphismProperty.Over.pullbackCompForgetIso (𝟙 X)).hom.app V ≫
          Over.pullbackId.hom.app ((Scheme.Etale.forget X).obj V)))
  refine h.trans ?_
  simp [Over.pullbackId, conjugateIsoEquiv, conjugateEquiv_apply_app, Over.mapPullbackAdj, Over.mapId]
  exact Category.id_comp _

theorem pushId_inv_app (G : SmallEtaleAbelianSheaf X) (V : (SmallEtaleSite X)ᵒᵖ) :
    ((smallEtalePushforwardId X).inv.app G).hom.app V =
      G.obj.map ((smallEtaleBaseChangeIdIso X).hom.app V.unop).op := rfl

end Site

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso restrCart_inv_app pushId_inv_app)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

private theorem restrAdj_unit_sec {A B : Scheme.{0}} (q : A ⟶ B) [IsOpenImmersion q]
    (F : SmallEtaleAbelianSheaf B) (V : B.Etale) :
    ((restrAdj q).unit.app F).hom.app (Opposite.op V) =
      F.obj.map ((etaleMapAdj q).counit.app V).op := rfl

/-- The restriction exchange for the square $(1,1,j,j)$ is trivial -/
theorem _root_.solution {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (H : IsPullback (𝟙 X) (𝟙 X) j j) (G : SmallEtaleAbelianSheaf X) :
    (restrAdj (𝟙 X)).unit.app G ≫ (smallEtalePushforward (𝟙 X)).map
      ((smallEtalePushforwardId X).inv.app ((restr (𝟙 X)).obj G) ≫
        (restrCartesianPushforwardIso j j (𝟙 X) (𝟙 X) H.flip).inv.app G ≫ (ShriekFin.rho j).hom.app G) =
      (smallEtalePushforwardId X).inv.app G := by
  ext V : 3
  obtain ⟨V⟩ := V
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, restrAdj_unit_sec, Functor.map_comp,
    WeilConjectures.Etale.push_map_app, pushId_inv_app, restrCart_inv_app]
  change G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _ = G.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso, NatIso.ofComponents_inv_app,
    MorphismProperty.Over.isoMk_inv_left]
  erw [WeilConjectures.CurveTrace.ParallelComponents.Pasting.baseChangeId_hom_left]
  simp only [Category.assoc]
  erw [IsPullback.isoPullback_inv_fst_assoc]
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst_assoc]
  exact (Category.id_comp _).trans (WeilConjectures.CurveTrace.ParallelComponents.Pasting.baseChangeId_hom_left V).symm

end WeilConjectures.Etale
end

end
