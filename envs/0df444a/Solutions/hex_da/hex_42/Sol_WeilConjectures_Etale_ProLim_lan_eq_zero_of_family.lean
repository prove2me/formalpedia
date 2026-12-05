-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.lan_eq_zero_of_family
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:59.050161+00:00
-- url     : https://prove2.me/submissions/ac985c21-e4d6-44ee-935e-3581a2232a9c

import Mathlib
import Definitions.hex_dd.hex_20.Def_WeilConjectures_Etale_ProLimitSep
import Definitions.hex_5f.hex_ca.Def_WeilConjectures_Etale_ProLimitCoverHeavy
import Theorems.hex_71.hex_58.Thm_WeilConjectures_Etale_ProLim_exists_common_stage
import Theorems.hex_e5.hex_dd.Thm_WeilConjectures_Etale_ProLim_exists_stage_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.lan_eq_zero_of_family`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

variable (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})

section Sep

variable {ι : Type u} [Finite ι] {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
  [QuasiSeparatedSpace V.left] {k : ι → I} {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale} [∀ α, CompactSpace (V' α).left]
  [∀ α, QuasiSeparatedSpace (V' α).left] (d : ∀ α, DescHom (a α) (V' α) V)

include hc hp in

/-- A section of the Kan extension vanishing on a descended cover vanishes -/
theorem _root_.solution
    (hsurj : ∀ x, ∃ α, x ∈ Set.range (descLim (c := c) (d α)).left)
    (z : ToType ((lanP p F).obj (op (limObj (c := c) i V))))
    (hz : ∀ α, (lanP p F).map (descLim (c := c) (d α)).op z = 0) : z = 0 := by

  obtain ⟨⟨l⟩, ζ, hζ⟩ := Concrete.colimit_exists_rep (stageF p hp i V F.obj)
    ((lanObjIso hc p hp i V F.obj).hom z)
  obtain ⟨m, b, b', hb'⟩ := exists_common_stage k a l
  let l₀ : Over i := Over.mk (b ≫ l.hom)
  let u₀ : l₀ ⟶ l := Over.homMk b rfl
  obtain ⟨l₁, g, hsurj₁⟩ := exists_stage_surjective hc d (l₀ := l₀) b' hb' hsurj
  let ζ₁ := F.obj.map (stageHom i V (g ≫ u₀)).op ζ
  have hw₁ : (lanObjIso hc p hp i V F.obj).hom z = colimit.ι (stageF p hp i V F.obj) (op l₁) ζ₁ := by
    rw [← hζ, ← colimit.w (stageF p hp i V F.obj) (g ≫ u₀).op]
    rfl

  have hkill (α : ι) : colimit.ι (stageF p hp (k α) (V' α) F.obj) (op (Over.mk (g.left ≫ b' α)))
      (F.obj.map (descStageAt (d α) l₁ (g.left ≫ b' α)
        (at_cond_trans g (b' α) (hb' α))).op ζ₁) = 0 := by
    have e := congrArg (fun φ ↦ φ ζ₁) (ι_lanObjIso_inv_mapGen hc p hp (d α)
      (Over.mk (g.left ≫ b' α)) l₁ (𝟙 l₁.left) (at_cond l₁ (g.left ≫ b' α)
        (at_cond_trans g (b' α) (hb' α))) F.obj)
    simp only [ConcreteCategory.comp_apply] at e
    rw [← hw₁, Iso.hom_inv_id_apply, hz α] at e
    have := congrArg (lanObjIso hc p hp (k α) (V' α) F.obj).hom e.symm
    rwa [Iso.inv_hom_id_apply, map_zero] at this
  have hmap {A B C : Y.Etale} (f : A ⟶ B) (g : B ⟶ C) (x : ToType (F.obj.obj (op C))) :
      F.obj.map (f ≫ g).op x = F.obj.map f.op (F.obj.map g.op x) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

  have hex (α : ι) : ∃ (n : (Over (k α))ᵒᵖ) (e : op (Over.mk (g.left ≫ b' α)) ⟶ n),
      (stageF p hp (k α) (V' α) F.obj).map e (F.obj.map (descStageAt (d α) l₁ (g.left ≫ b' α)
        (at_cond_trans g (b' α) (hb' α))).op ζ₁) = 0 := by
    obtain ⟨n, e, e', h⟩ := (Concrete.colimit_rep_eq_iff_exists _ _ (0 : ToType
      ((stageF p hp (k α) (V' α) F.obj).obj (op (Over.mk (g.left ≫ b' α)))))).1
      (by rw [hkill α, map_zero])
    exact ⟨n, e, h.trans (map_zero _)⟩
  choose n e he using hex
  obtain ⟨m₂, c₀, c', hc'⟩ := exists_common_stage (i := l₁.left) (fun α ↦ (n α).unop.left)
    (fun α ↦ (e α).unop.left) (Over.mk (𝟙 l₁.left))
  let l₂ : Over i := Over.mk (c₀ ≫ l₁.hom)
  let v : l₂ ⟶ l₁ := Over.homMk c₀ rfl
  have hsurj₂ := surjective_of_le d v (fun α ↦ g.left ≫ b' α)
    (fun α ↦ at_cond_trans g (b' α) (hb' α)) hsurj₁
  let ζ₂ := F.obj.map (stageHom i V v).op ζ₁
  have hcov := (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun α ↦ descStageAt (d α) l₂
    (v.left ≫ g.left ≫ b' α) (at_cond_trans v _ (at_cond_trans g (b' α) (hb' α))))).2
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hsurj₂ x))
  have hζ₂ : ζ₂ = 0 := by
    refine sheaf_eq_zero_of_ofArrows F _ hcov ζ₂ fun α ↦ ?_
    let σ₁ := descStageAt (d α) l₁ (g.left ≫ b' α) (at_cond_trans g (b' α) (hb' α))
    let σ₂ := descStageAt (d α) l₂ (v.left ≫ g.left ≫ b' α)
      (at_cond_trans v _ (at_cond_trans g (b' α) (hb' α)))
    have hq : c' α ≫ (n α).unop.hom = (Over.mk (v.left ≫ g.left ≫ b' α)).hom := by
      rw [← Over.w (e α).unop, ← Category.assoc, hc' α]
      change (c₀ ≫ 𝟙 l₁.left) ≫ (g.left ≫ b' α) = c₀ ≫ g.left ≫ b' α
      simp
    let q : Over.mk (v.left ≫ g.left ≫ b' α) ⟶ (n α).unop := Over.homMk (c' α) hq
    have hqe : q ≫ (e α).unop =
        (Over.homMk v.left rfl : Over.mk (v.left ≫ g.left ≫ b' α) ⟶ Over.mk (g.left ≫ b' α)) := by
      ext
      exact (hc' α).trans (Category.comp_id _)
    have hsq : σ₂ ≫ stageHom i V v = stageHom (k α) (V' α)
        (Over.homMk v.left rfl : Over.mk (v.left ≫ g.left ≫ b' α) ⟶ Over.mk (g.left ≫ b' α)) ≫ σ₁ :=
      MorphismProperty.Over.Hom.ext
        (isPullback_descStageAt (d α) v (g.left ≫ b' α) (at_cond_trans g (b' α) (hb' α))).w.symm
    change F.obj.map σ₂.op (F.obj.map (stageHom i V v).op ζ₁) = 0
    rw [← hmap, hsq, ← hqe, stageHom_comp, Category.assoc, hmap, hmap]
    have h0 : F.obj.map (stageHom (k α) (V' α) (e α).unop).op (F.obj.map σ₁.op ζ₁) = 0 := he α
    rw [h0, map_zero]
  have hw₂ : (lanObjIso hc p hp i V F.obj).hom z = colimit.ι (stageF p hp i V F.obj) (op l₂) ζ₂ := by
    rw [hw₁, ← colimit.w (stageF p hp i V F.obj) v.op]
    rfl
  rw [hζ₂, map_zero] at hw₂
  have := congrArg (lanObjIso hc p hp i V F.obj).inv hw₂
  rwa [Iso.hom_inv_id_apply, map_zero] at this

end Sep

end WeilConjectures.Etale.ProLim
end

end
