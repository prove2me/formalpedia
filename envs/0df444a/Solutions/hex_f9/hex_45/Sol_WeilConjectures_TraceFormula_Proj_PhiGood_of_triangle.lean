-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.PhiGood.of_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:48.709636+00:00
-- url     : https://prove2.me/submissions/e22c40c8-2f53-4fdf-88ed-3a8d2b471b2a

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity
import Theorems.hex_e9.hex_25.Thm_WeilConjectures_TraceFormula_Proj_five_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.PhiGood.of_triangle`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

section Good

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated] (V : 𝒞)

variable {Φ V}

/-- A good property is stable under extensions -/
theorem _root_.solution (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞) (h₁ : ΦGood Φ V T.obj₁)
    (h₃ : ΦGood Φ V T.obj₃) : ΦGood Φ V T.obj₂ := by
  intro n k
  let S := (Triangle.shiftFunctor 𝒞 k).obj T
  have hS : S ∈ distTriang 𝒞 := Triangle.shift_distinguished T hT k
  have hR : S.invRotate ∈ distTriang 𝒞 := inv_rot_of_distTriang S hS
  have hΦS := Φ.map_distinguished S hS
  have hΦR := Φ.map_distinguished S.invRotate hR
  have g₃m : ΦGood Φ V (S.obj₃⟦(-1 : ℤ)⟧) := (h₃.shift k).shift (-1)
  have g₁p : ΦGood Φ V (S.obj₁⟦(1 : ℤ)⟧) := (h₁.shift k).shift 1
  let W := V⟦n⟧
  refine five_bijective (Preadditive.rightComp W S.invRotate.mor₁)
    (Preadditive.rightComp W S.mor₁) (Preadditive.rightComp W S.mor₂)
    (Preadditive.rightComp W S.mor₃)
    (Preadditive.rightComp (Φ.obj W) (Φ.map S.invRotate.mor₁))
    (Preadditive.rightComp (Φ.obj W) (Φ.map S.mor₁))
    (Preadditive.rightComp (Φ.obj W) (Φ.map S.mor₂))
    (Preadditive.rightComp (Φ.obj W) (Φ.map S.mor₃))
    (mapHom Φ W _) (mapHom Φ W _) (mapHom Φ W _) (mapHom Φ W _) (mapHom Φ W _)
    (fun a ↦ Φ.map_comp _ _) (fun a ↦ Φ.map_comp _ _) (fun a ↦ Φ.map_comp _ _)
    (fun a ↦ Φ.map_comp _ _)
    (fun a ha ↦ (Triangle.coyoneda_exact₂ S.invRotate hR a ha).imp fun b hb ↦ hb.symm)
    (fun a ha ↦ (Triangle.coyoneda_exact₂ S hS a ha).imp fun b hb ↦ hb.symm)
    (fun a ha ↦ (Triangle.coyoneda_exact₃ S hS a ha).imp fun b hb ↦ hb.symm)
    (fun a ↦ by
      exact (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (comp_distTriang_mor_zero₁₂ _ hR)).trans comp_zero))
    (fun a ↦ by
      exact (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (comp_distTriang_mor_zero₁₂ _ hS)).trans comp_zero))
    (fun b hb ↦ (Triangle.coyoneda_exact₂ _ hΦR b hb).imp fun c hc ↦ hc.symm)
    (fun b hb ↦ (Triangle.coyoneda_exact₂ _ hΦS b hb).imp fun c hc ↦ hc.symm)
    (fun b hb ↦ by
      have hb' : b ≫ Φ.map S.mor₃ = 0 := hb
      have : b ≫ (Φ.mapTriangle.obj S).mor₃ = 0 := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hb').trans zero_comp)
      exact (Triangle.coyoneda_exact₃ _ hΦS b this).imp fun c hc ↦ hc.symm)
    (fun b ↦ by
      exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
        ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map (comp_distTriang_mor_zero₁₂ _ hS)).trans
          (Φ.map_zero _ _)))).trans comp_zero))
    (fun b ↦ by
      exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
        ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map (comp_distTriang_mor_zero₂₃ _ hS)).trans
          (Φ.map_zero _ _)))).trans comp_zero))
    (g₃m.bij n).2 (h₁ n k) (h₃ n k) (g₁p.bij n).1

end Good

section Bounded

open DerivedCategory

variable {𝒜 𝒟 : Type*}
  [Category* 𝒜]
  [Abelian 𝒜]
  [HasDerivedCategory 𝒜]
  [Category* 𝒟]
  [HasZeroObject 𝒟]
  [HasShift 𝒟 ℤ]
  [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒟]
  (Φ : DerivedCategory 𝒜 ⥤ 𝒟)
  [Φ.CommShift ℤ]
  [Φ.IsTriangulated]
  (V : DerivedCategory 𝒜)

end Bounded

end WeilConjectures.TraceFormula.Proj

end
