-- Prove2me | solution 1 for RamanujanPetersson.JacComplete.jacobian_smooth_proper_commGroup_classifies_degree_zero_families
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:50:30.829415+00:00
-- url     : https://prove2.me/submissions/2464767d-ce54-4030-8ef2-b96a2657a95d

import Mathlib
import Definitions.hex_a0.hex_d3.Def_RPLib_F2_058

set_option autoImplicit false

open Polynomial CategoryTheory Limits AlgebraicGeometry MonoidalCategory RamanujanPetersson

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    (F : Type) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F] :
    Smooth (JacComplete.Jac K F).hom ∧ IsSeparated (JacComplete.Jac K F).hom ∧
      IsProper (JacComplete.Jac K F).hom ∧ IsCommMonObj (JacComplete.Jac K F) ∧
      (∀ (V : Over (Spec (.of K))) [Smooth V.hom] [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
        (f : V.left.PartialMap (JacComplete.Jac K F).left),
        f.hom ≫ (JacComplete.Jac K F).hom = f.domain.ι ≫ V.hom →
          ∃! φ : V ⟶ JacComplete.Jac K F, f.domain.ι ≫ φ.left = f.hom) ∧
      ∀ (V : Over (Spec (.of K))) [Smooth V.hom] [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
        (U : V.left.Opens), Dense (U : Set V.left) →
        ∀ (n : ℕ) (p q : JacComplete.UO V U ⟶ JacComplete.PP K F n),
          ∃! φ : V ⟶ JacComplete.Jac K F, ∀ u : 𝟙_ (Over (Spec (.of K))) ⟶ JacComplete.UO V U,
            ((Multiplicative.toAdd (JacComplete.jacPicEquiv K F (u ≫ JacComplete.ιU V U ≫ φ)) :
                JacComplete.Pic0K K F) : JacComplete.PicK K F) =
              JacComplete.clsK K F
                (∑ i, Finsupp.single (JacComplete.kPl (u ≫ p ≫ JacComplete.prj K F n i)) 1 -
                  ∑ i, Finsupp.single (JacComplete.kPl (u ≫ q ≫ JacComplete.prj K F n i)) 1) := by
  open CategoryTheory.MonObj CartesianMonoidalCategory JacComplete in
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro V _ _ _ f hf
    exact ⟨extJ f hf, ι_extJ f hf, fun φ h =>
      eq_of_comp_eq f.dense_domain φ (extJ f hf) (h.trans (ι_extJ f hf).symm)⟩
  · intro V _ _ _ U hU n p q
    obtain ⟨Q⟩ := PlacesK.nonempty_infPlace K F
    let P0 : Places.Place K F := Sum.inr Q
    let g : UO V U ⟶ Jac K F := p ≫ PhiN P0 n * (q ≫ PhiN P0 n)⁻¹
    have hcoe : ∀ a b : Fin n → Places.Place K F,
        ((∑ i, ajCls K F P0 (a i) - ∑ i, ajCls K F P0 (b i) : Pic0K K F) : PicK K F) =
          clsK K F (∑ i, Finsupp.single (a i) 1 - ∑ i, Finsupp.single (b i) 1) := by
      intro a b
      rw [AddSubgroup.coe_sub, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
      show ∑ i, (clsK K F (Finsupp.single (a i) 1) - clsK K F (Finsupp.single P0 1)) -
        ∑ i, (clsK K F (Finsupp.single (b i) 1) - clsK K F (Finsupp.single P0 1)) = _
      have hs : ∀ c : Fin n → Places.Place K F,
          clsK K F (∑ i, Finsupp.single (c i) 1) = ∑ i, clsK K F (Finsupp.single (c i) 1) :=
        fun c => map_sum (QuotientAddGroup.mk' (PrincK K F)) _ _
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_sub_sub_cancel_right, clsK_sub, hs, hs]
    have hval : ∀ u : 𝟙_ (Over (Spec (.of K))) ⟶ UO V U,
        ((Multiplicative.toAdd (jacPicEquiv K F (u ≫ g)) : Pic0K K F) : PicK K F) =
          clsK K F (∑ i, Finsupp.single (kPl (u ≫ p ≫ prj K F n i)) 1 -
            ∑ i, Finsupp.single (kPl (u ≫ q ≫ prj K F n i)) 1) := by
      intro u
      show ((Multiplicative.toAdd (jacPicEquiv K F (u ≫ (p ≫ PhiN P0 n * (q ≫ PhiN P0 n)⁻¹))) :
        Pic0K K F) : PicK K F) = _
      rw [MonObj.comp_mul, GrpObj.comp_inv, map_mul, map_inv, ← Category.assoc u p, ← Category.assoc u q,
        PhiN_val, PhiN_val, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, ← sub_eq_add_neg, hcoe]
      simp only [Category.assoc]
    let f : V.left.PartialMap (Jac K F).left := ⟨U, hU, g.left⟩
    have hf : f.hom ≫ (Jac K F).hom = f.domain.ι ≫ V.hom := Over.w g
    have e : ιU V U ≫ extJ f hf = g := Over.OverMorphism.ext (ι_extJ f hf)
    refine ⟨extJ f hf, fun u => ?_, fun φ hφ => ?_⟩
    · rw [e]
      exact hval u
    · apply eq_of_kpt_eq hU
      intro u
      apply (jacPicEquiv K F).injective
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      rw [hφ u, e, hval]
