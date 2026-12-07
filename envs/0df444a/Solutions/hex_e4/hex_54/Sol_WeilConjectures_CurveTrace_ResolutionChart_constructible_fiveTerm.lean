-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ResolutionChart.constructible_fiveTerm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:49.839458+00:00
-- url     : https://prove2.me/submissions/0565009e-30d2-4600-b5fe-2e48a0468b97

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ResolutionChart.constructible_fiveTerm`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ResolutionChart
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {A B C D E : SmallEtaleAbelianSheaf X}

/-- The five-term lemma for constructible torsion sheaves -/
theorem _root_.solution (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)
    (h₀ : (ShortComplex.mk a b hab).Exact) (h₁ : (ShortComplex.mk b c hbc).Exact)
    (h₂ : (ShortComplex.mk c d hcd).Exact)
    (hA : IsConstructibleTorsion A) (hB : IsConstructibleTorsion B)
    (hD : IsConstructibleTorsion D) (hE : IsConstructibleTorsion E) :
    IsConstructibleTorsion C := by
  let j : cokernel a ⟶ C := cokernel.desc a b hab
  let p : C ⟶ kernel d := kernel.lift d c hcd
  haveI : Mono j := h₀.mono_cokernelDesc
  haveI : Epi p := h₂.epi_kernelLift
  have hjc : j ≫ c = 0 := by
    apply (cancel_epi (cokernel.π a)).1
    change cokernel.π a ≫ (cokernel.desc a b hab ≫ c) = cokernel.π a ≫ 0
    rw [← Category.assoc, cokernel.π_desc, hbc, comp_zero]
  have hjp : j ≫ p = 0 := by
    apply (cancel_mono (kernel.ι d)).1
    change (j ≫ kernel.lift d c hcd) ≫ kernel.ι d = 0 ≫ kernel.ι d
    rw [Category.assoc, kernel.lift_ι, hjc, zero_comp]
  let M := ShortComplex.mk j c hjc
  let N := ShortComplex.mk j p hjp
  let f : ShortComplex.mk b c hbc ⟶ M :=
    { τ₁ := cokernel.π a, τ₂ := 𝟙 C, τ₃ := 𝟙 D
      comm₁₂ := by simp [M, j]
      comm₂₃ := by simp [M] }
  have hM : M.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mp h₁
  let g : N ⟶ M :=
    { τ₁ := 𝟙 (cokernel a), τ₂ := 𝟙 C, τ₃ := kernel.ι d
      comm₁₂ := by simp [N, M]
      comm₂₃ := by simp [N, M, p] }
  have hN : N.ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono g).mpr hM }
  exact isConstructibleTorsion_extension N hN
    (isConstructibleTorsion_cokernel a hA hB) (isConstructibleTorsion_kernel d hD hE)

end WeilConjectures.CurveTrace.ResolutionChart
end

end
