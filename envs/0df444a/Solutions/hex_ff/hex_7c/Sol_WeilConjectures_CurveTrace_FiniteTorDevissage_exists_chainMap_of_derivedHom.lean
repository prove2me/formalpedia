-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteTorDevissage.exists_chainMap_of_derivedHom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:10:18.480532+00:00
-- url     : https://prove2.me/submissions/09690fa3-eb0c-4004-8d4f-ed7d3c4bebf2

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
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Theorems.hex_16.hex_79.Thm_WeilConjectures_CurveTrace_exists_isStrictlyLE_of_isBounded
set_option autoImplicit false

section

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

variable {C D : CochainComplex (ModuleCat R) ℤ}
  [∀ n, Module.Projective R (C.X n)] [∀ n, Module.Projective R (D.X n)]


lemma _root_.WeilConjectures.CurveTrace.isKProjective_of_isBounded (hC : WeilConjectures.CurveTrace.IsBounded C) : C.IsKProjective := by
  obtain ⟨d, hd⟩ := WeilConjectures.CurveTrace.exists_isStrictlyLE_of_isBounded hC
  have : C.IsStrictlyLE d := hd
  exact CochainComplex.isKProjective_of_projective C d

end WeilConjectures.CurveTrace

end

end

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

theorem _root_.solution [∀ i, Module.Projective R (K.X i)]
    (hK : WeilConjectures.CurveTrace.IsBounded K) (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ g : K ⟶ L, DerivedCategory.Q.map g = f := by
  let := WeilConjectures.CurveTrace.isKProjective_of_isBounded hK
  let H := HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)
  obtain ⟨a, ha⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (H.obj L)).surjective
    (e.hom.app K ≫ f ≫ e.inv.app L)
  obtain ⟨g, hg⟩ := H.map_surjective a
  refine ⟨g, ?_⟩
  have h := DerivedCategory.quotientCompQhIso_hom_naturality g
  rw [hg, ha] at h
  apply (cancel_epi (e.hom.app K)).1
  simpa only [e, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using h.symm

end WeilConjectures.CurveTrace.FiniteTorDevissage

end

end
