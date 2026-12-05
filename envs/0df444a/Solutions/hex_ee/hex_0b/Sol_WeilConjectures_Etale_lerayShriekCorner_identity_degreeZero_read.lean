-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_identity_degreeZero_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T07:54:43.65067+00:00
-- url     : https://prove2.me/submissions/d20a69b5-727a-41ff-81ec-d69218703a3b

import Mathlib
import Theorems.hex_87.hex_94.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_right
import Theorems.hex_d5.hex_84.Thm_WeilConjectures_Etale_lerayShriekCorner_clopen_degreeZero_diagram
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_identity_degreeZero_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.CurveTrace.GaloisPush (pushComp_id_right)

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem pco_unit {Y : Scheme.{0}} {f : Y ⟶ Y} (hf : f = 𝟙 Y) (A : SmallEtaleAbelianSheaf Y)
    (χ : A ⟶ (PF f).obj A) (H : f = f ≫ f)
    (h : (PF f).map χ = eqToHom (congrArg (fun g => (PF g).obj A) H) ≫ (PC f f).inv.app A) :
    χ = (smallEtalePushforwardId Y).inv.app A ≫ eqToHom (congrArg (fun g => (PF g).obj A) hf.symm) := by
  subst hf
  have n := (smallEtalePushforwardId Y).hom.naturality χ
  simp only [Functor.id_map] at n
  have c := pushComp_id_right (𝟙 Y) A
  simp only [eqToHom_refl, Category.comp_id]
  rw [← cancel_epi ((smallEtalePushforwardId Y).hom.app A), Iso.hom_inv_id_app, ← n, h, Category.assoc, c]
  simp [eqToHom_app]

private theorem pco_core {P Y : Scheme.{0}} (j : Y ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsFinite p] (hjp : j ≫ p = 𝟙 Y) (H : j ≫ p = ((j ≫ p) ≫ j) ≫ p) (A : SmallEtaleAbelianSheaf Y)
    (C₀ : (RfShriek.higher j p (2 * (0 + 0))).obj A ⟶
      (RfShriek.higher j p (2 * 0)).obj ((RfShriek.higher j p (2 * 0)).obj A))
    (Xm : A ⟶ (RfShriek.higher j p (2 * 0)).obj A) (hC : C₀ = (RfShriek.higher j p (2 * 0)).map Xm)
    (hg : C₀ ≫
      (RfShriek.higher j p (2 * 0)).map ((openFiniteModelZeroIso j p (2 * 0) rfl).hom.app A) ≫
      (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app ((PF (j ≫ p)).obj A) =
    (openFiniteModelZeroIso j p (2 * (0 + 0)) rfl).hom.app A ≫
      eqToHom (congrArg (fun f => (PF f).obj A) (H.trans (Category.assoc (j ≫ p) j p))) ≫
      (PC (j ≫ p) (j ≫ p)).inv.app A) :
    Xm ≫ (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app A =
      (smallEtalePushforwardId Y).inv.app A ≫ eqToHom (congrArg (fun g => (PF g).obj A) hjp.symm) := by
  subst hC
  rw [← Functor.map_comp_assoc] at hg

  rw [show (openFiniteModelZeroIso j p (2 * (0 + 0)) rfl).hom.app A =
    (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app A from rfl] at hg
  have hn := (openFiniteModelZeroIso j p (2 * 0) rfl).hom.naturality
    (Xm ≫ (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app A)
  have hP := (cancel_epi ((openFiniteModelZeroIso j p (2 * 0) rfl).hom.app A)).1 (hn.symm.trans hg)
  exact pco_unit hjp A _ (H.trans (Category.assoc (j ≫ p) j p)) hP

set_option backward.isDefEq.respectTransparency.types false in

/-- Reading of the Leray corner of a clopen finite model of the identity in degree zero -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {Y P : Scheme.{0}}
    (w : Y ⟶ Spec (.of K)) (j : Y ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ Y) [IsFinite p]
    [LocallyOfFiniteType (p ≫ w)] [TopologicalSpace.NoetherianSpace Y] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hrk : LocallyProjective K (p ≫ j))
    (hp₀ : LocallyProjective K ((p ≫ j) ≫ p)) (hjp : j ≫ p = 𝟙 Y) (H : j ≫ p = ((j ≫ p) ≫ j) ≫ p) (ℓ : ℕ)
    (hd : ∀ s : Y, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(Y, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf Y)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf Y) 0))
    [∀ x, ((lerayShriekAb j p).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb j p).obj ((G ⋙ Sp _ 0).obj x))) = 0) (ν : D)
    (Xm : G.obj ν ⟶ (RfShriek.higher j p (2 * 0)).obj (G.obj ν))
    (hC : ((lerayShriekCorner w j p j p j p hp hp hp H 0 0 ℓ hd hS G hG ht).hom.app ν :
        (RfShriek.higher j p (2 * 0)).obj (G.obj ν) ⟶ _) =
      (RfShriek.higher j p (2 * 0)).map Xm) :
    Xm ≫ (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app (G.obj ν) =
      (smallEtalePushforwardId Y).inv.app (G.obj ν) ≫
        eqToHom (congrArg (fun g => (PF g).obj (G.obj ν)) hjp.symm) := by
  have hg := lerayShriekCorner_clopen_degreeZero_diagram w j p j p j p hp hp hp hrk hp₀ H ℓ hd hS G hG ht ν
  exact pco_core j p hjp H _ _ Xm hC hg

end WeilConjectures.Etale
end

end
