-- Prove2me | solution 1 for WeilConjectures.Etale.dominating_model_factor_graph
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:49.295378+00:00
-- url     : https://prove2.me/submissions/af13491c-a472-4801-819e-2d75019c22cf

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph
import Theorems.hex_03.hex_70.Thm_WeilConjectures_Etale_exists_factor_through_image

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.dominating_model_factor_graph`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayCompactificationGraph)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- A common dominating model of two models factors through their compactification graph -/
theorem _root_.solution {K : Type} [Field K] {X P Q S T : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = (𝟙 X ≫ k) ≫ q)
    (u : X ⟶ T) [IsOpenImmersion u] [QuasiCompact u] (a : T ⟶ P) [IsProper a] (b : T ⟶ Q)
    (ha : LocallyProjective K a) (hab : a ≫ p = b ≫ q) (hua : u ≫ a = j) (hub : u ≫ b = k) :
    ∃ r : u.image ⟶ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).T,
      IsProper r ∧ LocallyProjective K r ∧
      u.toImage ≫ r = (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).u ∧
      r ≫ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).a = u.imageι ≫ a ∧
      r ≫ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).b = u.imageι ≫ b ∧
      IsPullback u.toImage (𝟙 X) r (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).u := by
  open WeilConjectures.TraceFormula.Glue in

  let i := pullback.lift j (𝟙 X ≫ k) h
  let G := lerayCompactificationGraph w j p k q (𝟙 X) hp hq h
  have hT : G.T = i.image := rfl
  have hGu : G.u = i.toImage := rfl
  have hGa : G.a = i.imageι ≫ pullback.fst p q := rfl
  have hGb : G.b = i.imageι ≫ pullback.snd p q := rfl

  let L := pullback.lift a b hab
  let g := u.imageι ≫ L
  have hg : u.toImage ≫ g = i := by
    apply pullback.hom_ext
    · simp only [g, L, i, Category.assoc, pullback.lift_fst, Scheme.Hom.toImage_imageι_assoc, hua]
    · simp only [g, L, i, Category.assoc, pullback.lift_snd, Scheme.Hom.toImage_imageι_assoc, hub,
        Category.id_comp]
  obtain ⟨r, hr1, hr2⟩ := exists_factor_through_image u i g hg
  have hra : r ≫ G.a = u.imageι ≫ a := by
    rw [hGa, ← Category.assoc, hr1]; simp only [g, L, Category.assoc, pullback.lift_fst]
  have hrb : r ≫ G.b = u.imageι ≫ b := by
    rw [hGb, ← Category.assoc, hr1]; simp only [g, L, Category.assoc, pullback.lift_snd]

  have hgp : IsProper g := by
    have e : g ≫ pullback.fst p q ≫ p = u.imageι ≫ a ≫ p := by
      simp only [g, L, Category.assoc, pullback.lift_fst_assoc]
    have : IsProper (g ≫ pullback.fst p q ≫ p) := by rw [e]; infer_instance
    have : IsSeparated (pullback.fst p q ≫ p) := inferInstance
    exact IsProper.of_comp g (pullback.fst p q ≫ p)
  have hrp : IsProper r := by
    have : IsProper (r ≫ i.imageι) := by rw [hr1]; exact hgp
    exact IsProper.of_comp r i.imageι

  have hL : LocallyProjective K L := by
    let s := pullback.lift L (𝟙 T) (by rw [pullback.lift_fst, Category.id_comp]) (f := pullback.fst p q) (g := a)
    have hs : s ≫ pullback.snd (pullback.fst p q) a = 𝟙 T := pullback.lift_snd _ _ _
    have : IsClosedImmersion s := by
      have : IsClosedImmersion (s ≫ pullback.snd (pullback.fst p q) a) := by
        rw [hs]; infer_instance
      exact IsClosedImmersion.of_comp s (pullback.snd (pullback.fst p q) a)
    have hpr := WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst (pullback.fst p q) a
      (p ≫ w) ha
    have := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed s hpr
    rwa [pullback.lift_fst] at this
  have hgL : LocallyProjective K g := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed _ hL

  have hrL : LocallyProjective K r := by
    let σ := pullback.lift r (𝟙 u.image) (by rw [hr1, Category.id_comp]) (f := i.imageι) (g := g)
    have hσ : σ ≫ pullback.snd i.imageι g = 𝟙 _ := pullback.lift_snd _ _ _
    have : IsClosedImmersion σ := by
      have : IsClosedImmersion (σ ≫ pullback.snd i.imageι g) := by rw [hσ]; infer_instance
      exact IsClosedImmersion.of_comp σ (pullback.snd i.imageι g)
    have hpr := WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst i.imageι g
      (pullback.fst p q ≫ p ≫ w) hgL
    have := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed σ hpr
    rwa [pullback.lift_fst] at this

  have hbig := WeilConjectures.TraceFormula.Glue.isPullback_toImage_of_section u a j hua
  rw [← hra] at hbig
  have hsq : IsPullback u.toImage (𝟙 X) r G.u := by
    refine IsPullback.of_bot ?_ (by rw [hr2, Category.id_comp]; rfl) G.leftSquare
    simpa only [Category.id_comp, Category.assoc] using hbig
  exact ⟨r, hrp, hrL, hr2, hra, hrb, hsq⟩

end WeilConjectures.Etale
end

end
