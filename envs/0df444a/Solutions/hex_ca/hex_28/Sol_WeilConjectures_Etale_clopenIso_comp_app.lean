-- Prove2me | solution 1 for WeilConjectures.Etale.clopenIso_comp_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:41.807765+00:00
-- url     : https://prove2.me/submissions/afa21df2-1eac-4fdc-865c-4f517e6f4b7a

import Mathlib
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Theorems.hex_a9.hex_15.Thm_WeilConjectures_Etale_shriekAdj_counit_comp_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.clopenIso_comp_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end Setting

theorem restrCompIso_hom_app_app {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (k : X ⟶ Y)
    [IsOpenImmersion k] (G : SmallEtaleAbelianSheaf Y) (W : U.Etale) :
    ((restrCompIso j k).hom.app G).hom.app (op W) =
      G.obj.map ((etaleMapCompIso j k).inv.app W).op := by
  simp [restrCompIso]
  exact Category.comp_id _

theorem restr_map_app {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {A B : SmallEtaleAbelianSheaf X} (α : A ⟶ B) (W : U.Etale) :
    ((restr j).map α).hom.app (op W) = α.hom.app (op ((etaleMap j).obj W)) := rfl

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end Setting2

section Geom

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U U' : Scheme.{0}}
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (j' : U' ⟶ U)
  [IsOpenImmersion j']

end Geom

section LambdaForget

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambda

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

variable (iU' : Ub' ⟶ Xb)
  [IsOpenImmersion iU']

end PhiLambdaGen

section OpenSide

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U U' : Scheme.{0}}
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (j' : U' ⟶ U)
  [IsOpenImmersion j']

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.PullbackCoh (restr_map_app restrCompIso_hom_app_app)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

private theorem uc_counit_sec {A B : Scheme.{0}} (q : A ⟶ B) [IsOpenImmersion q]
    (F : SmallEtaleAbelianSheaf A) (V : A.Etale) :
    ((restrAdj q).counit.app F).hom.app (Opposite.op V) =
      F.obj.map ((etaleMapAdj q).unit.app V).op := rfl

private theorem uc_K {U V P : Scheme.{0}} (f : U ⟶ V) [IsOpenImmersion f] (g : V ⟶ P) [IsOpenImmersion g]
    (N : SmallEtaleAbelianSheaf U) :
    (restrAdj (f ≫ g)).counit.app N =
      (restrCompIso f g).hom.app ((PF (f ≫ g)).obj N) ≫
        (restr f).map ((restr g).map ((PC f g).inv.app N)) ≫
        (restr f).map ((restrAdj g).counit.app ((PF f).obj N)) ≫ (restrAdj f).counit.app N := by
  ext W : 3
  obtain ⟨W⟩ := W
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, restr_map_app, uc_counit_sec,
    restrCompIso_hom_app_app]
  rw [smallEtalePushforwardComp_inv_app_app]
  change N.obj.map _ = N.obj.map _ ≫ N.obj.map _ ≫ N.obj.map _ ≫ N.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  apply Limits.pullback.hom_ext
  all_goals
    simp only [Functor.op_map, Quiver.Hom.unop_op]
    dsimp only [ShriekFin.bcMap_left, ShriekFin.etaleUnit_left]
    simp [etaleMapCompIso]

private theorem uc_rhoInv {U V P : Scheme.{0}} (f : U ⟶ V) [IsOpenImmersion f] [IsClosedImmersion f]
    (g : V ⟶ P) [IsOpenImmersion g] [IsClosedImmersion g] (N : SmallEtaleAbelianSheaf U) :
    (ShriekFin.rho (f ≫ g)).inv.app N ≫ (restrCompIso f g).hom.app ((PF (f ≫ g)).obj N) =
      (ShriekFin.rho f).inv.app N ≫ (restr f).map ((ShriekFin.rho g).inv.app ((PF f).obj N)) ≫
        (restr f).map ((restr g).map ((PC f g).hom.app N)) := by
  have hK : (ShriekFin.rho (f ≫ g)).hom.app N =
      (restrCompIso f g).hom.app ((PF (f ≫ g)).obj N) ≫
        (restr f).map ((restr g).map ((PC f g).inv.app N)) ≫
        (restr f).map ((ShriekFin.rho g).hom.app ((PF f).obj N)) ≫ (ShriekFin.rho f).hom.app N :=
    uc_K f g N
  have hR : (restrCompIso f g).hom.app ((PF (f ≫ g)).obj N) =
      (ShriekFin.rho (f ≫ g)).hom.app N ≫ (ShriekFin.rho f).inv.app N ≫
        (restr f).map ((ShriekFin.rho g).inv.app ((PF f).obj N)) ≫
        (restr f).map ((restr g).map ((PC f g).hom.app N)) := by
    rw [hK]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  rw [hR, Iso.inv_hom_id_app_assoc]

private theorem uc_clopen {A B : Scheme.{0}} (e : A ⟶ B) [IsOpenImmersion e] [IsClosedImmersion e]
    (N : SmallEtaleAbelianSheaf A) :
    (ShriekFin.clopenIso e).hom.app N =
      (shriek e).map ((ShriekFin.rho e).inv.app N) ≫ (shriekAdj e).counit.app ((PF e).obj N) := rfl

/-- The identification $j_!\cong j_*$ for open and closed immersions is compatible with composition -/
theorem _root_.solution {U V P : Scheme.{0}} (f : U ⟶ V) [IsOpenImmersion f] [IsClosedImmersion f]
    (g : V ⟶ P) [IsOpenImmersion g] [IsClosedImmersion g] (N : SmallEtaleAbelianSheaf U) :
    (ShriekFin.clopenIso (f ≫ g)).hom.app N =
      (shriekCompIso f g).hom.app N ≫ (shriek g).map ((ShriekFin.clopenIso f).hom.app N) ≫
        (ShriekFin.clopenIso g).hom.app ((smallEtalePushforward f).obj N) ≫
        (smallEtalePushforwardComp f g).hom.app N := by
  rw [uc_clopen (f ≫ g), shriekAdj_counit_comp_app f g, uc_clopen f, uc_clopen g]
  rw [reassoc_of% ((shriekCompIso f g).hom.naturality ((ShriekFin.rho (f ≫ g)).inv.app N))]
  have nE : (shriek g).map ((restr g).map ((PC f g).hom.app N)) ≫ (shriekAdj g).counit.app ((PF (f ≫ g)).obj N) =
      (shriekAdj g).counit.app ((PF g).obj ((PF f).obj N)) ≫ (PC f g).hom.app N :=
    (shriekAdj g).counit.naturality ((PC f g).hom.app N)
  simp only [Category.assoc]
  rw [← nE]
  congr 1
  simp only [← Functor.map_comp_assoc]
  congr 2
  have nF : (shriek f).map ((restr f).map
        ((ShriekFin.rho g).inv.app ((PF f).obj N) ≫ (restr g).map ((PC f g).hom.app N))) ≫
        (shriekAdj f).counit.app ((restr g).obj ((PF (f ≫ g)).obj N)) =
      (shriekAdj f).counit.app ((PF f).obj N) ≫
        (ShriekFin.rho g).inv.app ((PF f).obj N) ≫ (restr g).map ((PC f g).hom.app N) :=
    (shriekAdj f).counit.naturality _
  simp only [Category.assoc]
  rw [← nF, ← Functor.map_comp_assoc, uc_rhoInv f g N]
  simp only [Functor.map_comp, Category.assoc]

end WeilConjectures.Etale
end

end
