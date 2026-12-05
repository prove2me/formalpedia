-- Prove2me | solution 1 for WeilConjectures.Etale.restrict_stage_rsl
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:54:08.408028+00:00
-- url     : https://prove2.me/submissions/85d29785-6247-4809-8238-390403a46cfa

import Mathlib
import Theorems.hex_6c.hex_d6.Thm_WeilConjectures_Etale_restrict_stage
import Theorems.hex_8e.hex_e7.Thm_WeilConjectures_Etale_rsl_stage_facts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrict_stage_rsl`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

/-- Passing the relative step along a transition map of the neighbourhood system -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] (w₀ : W₀) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) {i k : I₀ s} (g : k ⟶ i) {U : Scheme.{0}}
    (j : U ⟶ bcW₀ D e j₀ (RSL.phi s i)) [AlgebraicGeometry.Etale j] [IsAffine U] (u : U)
    (hu : pullback.fst j₀ _ (j u) = w₀) (y : Spec (.of (OSh s)))
    (hy : Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op i)).hom) y =
      bcPi D e j₀ (RSL.phi s i) (j u)) (ν : ℕ) :
    ∃ (U' : Scheme.{0}) (j₂ : U' ⟶ bcW₀ D e j₀ (RSL.phi s k)) (_ : AlgebraicGeometry.Etale j₂)
      (u' : U'), IsAffine U' ∧ pullback.fst j₀ _ (j₂ u') = w₀ ∧
      (∃ y' : Spec (.of (OSh s)),
        Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op k)).hom) y' =
          bcPi D e j₀ (RSL.phi s k) (j₂ u')) ∧
      (∀ q, (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).map
          ((bcHigher D e (RSL.phi s i) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s i)) j ν)) = 0 →
        (bcHigher D e (RSL.phi s k) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s k)) j₂ ν) = 0) ∧
      ((∃ (α : (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).obj
            ((bcHigher D e (RSL.phi s i) 2).obj (shriekGen ℓ (j ≫ bcJ₀ D e j₀ (RSL.phi s i)) ν)) ⟶
            (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).obj
              (shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op i))))) ν))
          (β : (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).obj
              (shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op i))))) ν) ⟶
            (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).obj
              ((bcHigher D e (RSL.phi s i) 2).obj (shriekGen ℓ (bcJ₀ D e j₀ (RSL.phi s i)) ν))),
          α ≫ β = (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).map
            ((bcHigher D e (RSL.phi s i) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s i)) j ν))) →
        ∃ (α : (bcHigher D e (RSL.phi s k) 2).obj
              (shriekGen ℓ (j₂ ≫ bcJ₀ D e j₀ (RSL.phi s k)) ν) ⟶
            shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op k))))) ν)
          (β : shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op k))))) ν ⟶
            (bcHigher D e (RSL.phi s k) 2).obj (shriekGen ℓ (bcJ₀ D e j₀ (RSL.phi s k)) ν)),
          α ≫ β = (bcHigher D e (RSL.phi s k) 2).map
            (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s k)) j₂ ν)) := by
  have hEt := (rsl_stage_facts s).2.2 g
  have hw : CommRingCat.ofHom ((RSL.Rf s).map g.op).hom ≫
      CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op k)).hom =
      CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op i)).hom := (RSL.coc s).w g.op
  have hy₂ : Spec.map (CommRingCat.ofHom ((RSL.Rf s).map g.op).hom)
      (Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op k)).hom) y) =
        bcPi D e j₀ (RSL.phi s i) (j u) :=
    (Scheme.Hom.comp_apply _ _ y).symm.trans
      ((congrArg (fun m ↦ m y) ((Spec.map_comp _ _).symm.trans (congrArg Spec.map hw))).trans hy)
  have H := restrict_stage ℓ D e j₀ w₀ (RSL.phi s i) ((RSL.Rf s).map g.op).hom (RSL.phi s k)
    ((rsl_stage_facts s).1 g).symm j u hu _ hy₂ ν
  have e2 : Spec.map (CommRingCat.ofHom ((RSL.Rf s).map g.op).hom) =
      ((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g := rfl
  rw [e2] at H
  obtain ⟨U', j₂, hj₂, u', hU', hpt', hy', hnull, hfact⟩ := H
  exact ⟨U', j₂, hj₂, u', hU', hpt', ⟨y, hy'.symm⟩, hnull, hfact⟩

end WeilConjectures.Etale
end

end
