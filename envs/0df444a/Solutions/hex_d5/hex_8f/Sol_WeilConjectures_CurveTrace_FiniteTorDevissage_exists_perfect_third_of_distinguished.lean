-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteTorDevissage.exists_perfect_third_of_distinguished
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:32:10.318288+00:00
-- url     : https://prove2.me/submissions/c2f87f36-71cb-4da8-a2fa-ab980c325e6a

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_2b.hex_af.Def_WeilConjectures_CurveTrace_PerfectMappingConeTerms
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Theorems.hex_ff.hex_7c.Thm_WeilConjectures_CurveTrace_FiniteTorDevissage_exists_chainMap_of_derivedHom
import Theorems.hex_b5.hex_d9.Thm_WeilConjectures_CurveTrace_mappingCone_isBounded
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex CochainComplex

namespace WeilConjectures.CurveTrace.FiniteTorDevissage

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u v

variable {R : Type u} [Ring R]
  {K L : CochainComplex (ModuleCat.{v} R) ℤ}

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem _root_.solution
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)]
    [∀ i, Module.Finite R (L.X i)] [∀ i, Module.Projective R (L.X i)]
    (hK : WeilConjectures.CurveTrace.IsBounded K) (hL : WeilConjectures.CurveTrace.IsBounded L)
    (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{v} R)))
    (eK : DerivedCategory.Q.obj K ≅ T.obj₁)
    (eL : DerivedCategory.Q.obj L ≅ T.obj₂) :
    ∃ (P : CochainComplex (ModuleCat.{v} R) ℤ),
      WeilConjectures.CurveTrace.IsBounded P ∧ (∀ i, Module.Finite R (P.X i)) ∧
        (∀ i, Module.Projective R (P.X i)) ∧
          (∀ a : ℤ, K.IsStrictlyGE (a + 1) → L.IsStrictlyGE a → P.IsStrictlyGE a) ∧
          Nonempty (DerivedCategory.Q.obj P ≅ T.obj₃) := by
  obtain ⟨g, hg⟩ := WeilConjectures.CurveTrace.FiniteTorDevissage.exists_chainMap_of_derivedHom hK (eK.hom ≫ T.mor₁ ≫ eL.inv)
  let S := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle g)
  have hS : S ∈ distTriang (DerivedCategory (ModuleCat.{v} R)) :=
    DerivedCategory.mappingCone_triangle_distinguished g
  have comm : S.mor₁ ≫ eL.hom = eK.hom ≫ T.mor₁ := by
    change DerivedCategory.Q.map g ≫ eL.hom = _
    rw [hg]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let e := isoTriangleOfIso₁₂ S T hS hT eK eL comm
  exact ⟨mappingCone g, WeilConjectures.CurveTrace.mappingCone_isBounded g hK hL,
    WeilConjectures.CurveTrace.mappingConeTerm_finite g, WeilConjectures.CurveTrace.mappingConeTerm_projective g,
    fun a _ _ => CochainComplex.isStrictlyGE_mappingCone g (a + 1) a a, ⟨Triangle.π₃.mapIso e⟩⟩

end WeilConjectures.CurveTrace.FiniteTorDevissage

end

end
