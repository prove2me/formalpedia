-- Prove2me | solution 1 for WeilConjectures.Etale.fib_iso_nested
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:03.299175+00:00
-- url     : https://prove2.me/submissions/339ca46c-4cbe-4f71-b241-875b62104d5c

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.fib_iso_nested`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal (fib fibMap)

open WeilConjectures WeilConjectures.Etale in

/-- Geometric fibres of nested fibre products -/
theorem _root_.solution {Ω O : Type} [Field Ω] [CommRing O]
    {P S W V U Y' U' : Scheme.{0}} (f : P ⟶ S) (a : W ⟶ P) (J : V ⟶ W) (g : U ⟶ V)
    (v : Spec (.of O) ⟶ S) (t : Spec (.of Ω) ⟶ Spec (.of O)) (q : Y' ⟶ Spec (.of O)) (w : Y' ⟶ V)
    (hw : IsPullback w q (J ≫ a ≫ f) v) (k : U' ⟶ Y') (x : U' ⟶ U) (hx : IsPullback x k g w) :
    ∃ (e₁ : fib t q ≅ pullback J (pullback.fst a (pullback.fst f (t ≫ v))))
      (e₂ : fib t (k ≫ q) ≅ pullback g (pullback.fst J (pullback.fst a (pullback.fst f (t ≫ v))))),
      e₂.hom ≫ pullback.snd g (pullback.fst J (pullback.fst a (pullback.fst f (t ≫ v)))) =
        fibMap t q k ≫ e₁.hom := by

  have HV := WeilConjectures.Etale.isPullback_iterated J a f (t ≫ v)

  have HY : IsPullback (pullback.fst q t ≫ w) (pullback.snd q t) (J ≫ a ≫ f) (t ≫ v) :=
    (IsPullback.of_hasPullback q t).paste_horiz hw
  let e₁ := HY.isoIsPullback _ _ HV

  have HU0 := IsPullback.of_hasPullback g (pullback.fst J (pullback.fst a (pullback.fst f (t ≫ v))))
  have HU : IsPullback (pullback.fst g _) (pullback.snd g _ ≫
      (pullback.snd J (pullback.fst a (pullback.fst f (t ≫ v))) ≫
        pullback.snd a (pullback.fst f (t ≫ v)) ≫ pullback.snd f (t ≫ v))) (g ≫ J ≫ a ≫ f) (t ≫ v) :=
    HU0.paste_vert HV

  have HU' : IsPullback (pullback.fst (k ≫ q) t ≫ x) (pullback.snd (k ≫ q) t) (g ≫ J ≫ a ≫ f)
      (t ≫ v) :=
    (IsPullback.of_hasPullback (k ≫ q) t).paste_horiz (hx.paste_vert hw)
  let e₂ := HU'.isoIsPullback _ _ HU
  refine ⟨e₁, e₂, HV.hom_ext ?_ ?_⟩
  · have hc := pullback.condition (f := g)
      (g := pullback.fst J (pullback.fst a (pullback.fst f (t ≫ v))))
    have hfm : fibMap t q k ≫ pullback.fst q t = pullback.fst (k ≫ q) t ≫ k :=
      pullback.lift_fst _ _ _
    simp only [Category.assoc]
    rw [← hc, HU'.isoIsPullback_hom_fst_assoc, HY.isoIsPullback_hom_fst, reassoc_of% hfm,
      Category.assoc, hx.w]
  · have hfm : fibMap t q k ≫ pullback.snd q t = pullback.snd (k ≫ q) t ≫ 𝟙 _ :=
      pullback.lift_snd _ _ _
    simp only [Category.assoc]
    rw [HY.isoIsPullback_hom_snd, hfm, Category.comp_id]
    exact HU'.isoIsPullback_hom_snd _ _ HU
end

end
