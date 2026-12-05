-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.traceComponent_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:13.550501+00:00
-- url     : https://prove2.me/submissions/baff18e8-b2b7-4945-9856-4bb17db4b0af

import Mathlib
import Definitions.hex_3c.hex_71.Def_WeilConjectures_CurveTrace_PerfectFiniteStalkNaturality
import Theorems.hex_15.hex_8f.Thm_WeilConjectures_Etale_TraceFlat_componentIso_comp
import Theorems.hex_9f.hex_e0.Thm_WeilConjectures_Etale_TraceFlat_stalkMap_comp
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
# Solution of `WeilConjectures.Etale.TraceFlat.traceComponent_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

private theorem transport_component {D : Type*} [Category* D]
    {A B C E : D} (e₀ : A ≅ E) (e₁ : B ≅ C) (e₂ : C ≅ E) (a : A ⟶ B)
    (h : e₀.inv ≫ a = e₂.inv ≫ e₁.inv) :
    a ≫ e₁.hom ≫ e₂.hom = e₀.hom := by
  apply (cancel_epi e₀.inv).1
  rw [reassoc_of% h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Iso.inv_hom_id]

private theorem compose_components {D : Type*} [Category* D]
    {A B C E T T' U W : D}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ E} {d : E ⟶ T'}
    {s : B ⟶ T'} {m : A ⟶ T} {α : T ⟶ T'}
    {i : T' ⟶ U} {j : U ⟶ W} {k : T ⟶ W}
    (h₀ : b ≫ c ≫ d = s) (h₁ : a ≫ s = m ≫ α) (h₂ : α ≫ i ≫ j = k) :
    a ≫ b ≫ c ≫ d ≫ i ≫ j = m ≫ k := by
  rw [reassoc_of% h₀, reassoc_of% h₁, h₂]

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "pt" => Scheme.pointSmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Stalk trace components of a composite -/
theorem _root_.solution {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z)
    (t : FibPt (f ≫ g) s) (F : SmallEtaleAbelianSheaf Z) :
    let u : FibPt g s := ⟨t.val ≫ f, (Category.assoc _ _ _).trans t.property⟩
    let w : FibPt f u.val := ⟨t.val, rfl⟩
    let H := (PB g).obj F
    let G := (PB f).obj H
    (pt s).sheafFiber.map
        ((PF (f ≫ g)).map ((smallEtalePullbackComp f g).hom.app F) ≫
          (smallEtalePushforwardComp f g).inv.app G) ≫
      stalkMap g s ((PF f).obj G) u ≫ traceComponent f u.val H w ≫
        (componentIso g s F u).hom =
    traceComponent (f ≫ g) s F t := by
  intro u w H G
  let S := (pt s).sheafFiber (A := Ab.{1})
  let T := (pt t.val).sheafFiber (A := Ab.{1})
  let p := S.mapIso ((smallEtalePushforwardComp f g).app G)
  let a := (smallEtalePullbackComp f g).hom.app F
  let m := stalkMap (f ≫ g) s G t
  let m₀ := stalkMap (f ≫ g) s ((PB (f ≫ g)).obj F) t
  let q := stalkMap g s ((PF f).obj G) u
  let q' := stalkMap f u.val G w
  let I₀ := componentIso (f ≫ g) s F t
  let I₁ := componentIso f u.val H w
  let I₂ := componentIso g s F u
  have hst : p.hom ≫ m = q ≫ q' := stalkMap_comp f g s t G
  have h₀ : p.inv ≫ q ≫ q' = m :=
    (congrArg (fun k ↦ p.inv ≫ k) hst.symm).trans (p.inv_hom_id_assoc m)
  have h₁ : S.map ((PF (f ≫ g)).map a) ≫ m = m₀ ≫ T.map a :=
    CurveTrace.finiteStalkMap_naturality (f ≫ g) s a t
  have e : I₀.inv ≫ T.map a = I₂.inv ≫ I₁.inv := componentIso_comp f g s t F
  have h₂ : T.map a ≫ I₁.hom ≫ I₂.hom = I₀.hom :=
    transport_component I₀ I₁ I₂ _ e
  change S.map ((PF (f ≫ g)).map a ≫ (smallEtalePushforwardComp f g).inv.app G) ≫
    q ≫ (q' ≫ I₁.hom) ≫ I₂.hom = m₀ ≫ I₀.hom
  rw [S.map_comp]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦ S.map ((PF (f ≫ g)).map a) ≫ p.inv ≫ q ≫ k)
      (Category.assoc q' I₁.hom I₂.hom)).trans (compose_components h₀ h₁ h₂))

end WeilConjectures.Etale.TraceFlat
end

end
