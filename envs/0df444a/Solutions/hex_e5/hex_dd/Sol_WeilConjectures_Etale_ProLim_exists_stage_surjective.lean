-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.exists_stage_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:57.562452+00:00
-- url     : https://prove2.me/submissions/4a7eeb00-6181-4ae1-9afa-f31bda6a2323

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms
import Definitions.hex_8c.hex_b0.Def_WeilConjectures_Etale_ProLimitDescendedRefinement
import Definitions.hex_46.hex_c1.Def_WeilConjectures_Etale_ProLimitStageMaps
import Theorems.hex_8d.hex_43.Thm_WeilConjectures_Etale_ProLim_isPullback_descStageAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.exists_stage_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c)

section Family

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  {ι : Type*} [Finite ι] {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
  [QuasiSeparatedSpace V.left] {k : ι → I} {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale} (d : ∀ α, DescHom (a α) (V' α) V)

include hc in

/-- Joint surjectivity of descended covers holds at a finite stage -/
theorem _root_.solution {l₀ : Over i} (b'₀ : ∀ α, l₀.left ⟶ k α)
    (h₀ : ∀ α, b'₀ α ≫ a α = l₀.hom)
    (hsurj : ∀ x, ∃ α, x ∈ Set.range (descLim (c := c) (d α)).left) :
    ∃ (l : Over i) (g : l ⟶ l₀), ∀ x, ∃ α, x ∈ Set.range
      (descStageAt (d α) l (g.left ≫ b'₀ α) (at_cond_trans g (b'₀ α) (h₀ α))).left := by
  have hopen (α : ι) : IsOpen (Set.range (descStageAt (d α) l₀ (b'₀ α) (h₀ α)).left) := by
    have := etale_left (descStageAt (d α) l₀ (b'₀ α) (h₀ α))
    exact (descStageAt (d α) l₀ (b'₀ α) (h₀ α)).left.isOpenMap.isOpen_range
  let O : ((stageD i V).obj l₀).Opens := ⨆ α, ⟨_, hopen α⟩
  have hO : (stageCone (c := c) i V).π.app l₀ ⁻¹ᵁ O = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, TopologicalSpace.Opens.coe_top,
      Set.mem_univ, iff_true]
    obtain ⟨α, y, rfl⟩ := hsurj x
    have e := descLim_π (c := c) (d α) (Over.mk (b'₀ α)) l₀ (𝟙 l₀.left) (at_cond l₀ (b'₀ α) (h₀ α))
    have : (stageCone (c := c) i V).π.app l₀ ((descLim (c := c) (d α)).left y) =
        (descStageAt (d α) l₀ (b'₀ α) (h₀ α)).left (limπ (c := c) (k α) (V' α) (Over.mk (b'₀ α)) y) := by
      have e' := congrArg (fun φ ↦ φ y) e
      simp only [Scheme.Hom.comp_apply] at e'
      exact e'
    rw [this]
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨α, ⟨_, rfl⟩⟩
  obtain ⟨l, g, hg⟩ := exists_map_eq_top (stageD i V) (stageCone (c := c) i V) (isLimitStage hc i V) O hO
  refine ⟨l, g, fun x ↦ ?_⟩
  have hx : (stageD i V).map g x ∈ O := by
    have : x ∈ (stageD i V).map g ⁻¹ᵁ O := by rw [hg]; trivial
    exact this
  obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  obtain ⟨y, hy⟩ := hα
  obtain ⟨z, -, hz⟩ := exists_preimage_of_isPullback
    (isPullback_descStageAt (d α) g (b'₀ α) (h₀ α)) y x hy
  exact ⟨α, z, hz⟩

end Family

end WeilConjectures.Etale.ProLim
end

end
