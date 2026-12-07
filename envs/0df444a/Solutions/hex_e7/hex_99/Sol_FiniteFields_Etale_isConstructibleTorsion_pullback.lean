-- Prove2me | solution 1 for FiniteFields.Etale.isConstructibleTorsion_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:48.982354+00:00
-- url     : https://prove2.me/submissions/ae869f57-60b8-4d72-ab51-ab044f0da1b7

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `FiniteFields.Etale.isConstructibleTorsion_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private FiniteFields.Etale.AffineFactorCover FiniteFields.Etale.AffineFactorCover.n FiniteFields.Etale.AffineFactorCover.partition FiniteFields.Etale.AffineFactorCover.pieceIdeal FiniteFields.Etale.AffineFactorCover.pieceMap FiniteFields.Etale.AffineFactorCover.pieceToTarget FiniteFields.Etale.AffineFactorCover.source FiniteFields.Etale.AffineFactorCover.target FiniteFields.Etale.flattenStratifications from Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
open private FiniteFields.Etale.AffineFactorCover.range_pullback_comp_pieceMap_constructible FiniteFields.Etale.exists_affineFactorCover FiniteFields.Etale.finiteLocallyConstant_on_affineFactorPiece from Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace FiniteFields.Etale
open private AffineFactorCover AffineFactorCover.n AffineFactorCover.partition AffineFactorCover.pieceIdeal AffineFactorCover.pieceMap AffineFactorCover.pieceToTarget AffineFactorCover.source AffineFactorCover.target flattenStratifications from Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
open private AffineFactorCover.range_pullback_comp_pieceMap_constructible exists_affineFactorCover finiteLocallyConstant_on_affineFactorPiece from Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement

open AlgebraicGeometry Topology

universe u

/-- The pullback of a constructible torsion étale sheaf is constructible torsion -/
theorem _root_.solution {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F : SmallEtaleAbelianSheaf X} (hF : IsConstructibleTorsion F) :
    IsConstructibleTorsion ((smallEtalePullback f).obj F) := by
  intro V
  let q := V.1.ι ≫ f
  let C : AffineFactorCover q := (exists_affineFactorCover q).some
  choose S hS using fun i : Fin (AffineFactorCover.n C) => hF ((AffineFactorCover.target C) i)
  let P := (AffineFactorCover.partition C)
  let T : ∀ i : P.ι, ConstructibleEtaleStratification (P.stratum i) :=
    fun i => (S i.down).pullback ((AffineFactorCover.pieceToTarget C) i.down)
  let R : ConstructibleEtaleStratification V.1.toScheme :=
    flattenStratifications P T (fun i j =>
      C.range_pullback_comp_pieceMap_constructible i.down (S i.down) j)
  refine ⟨R, fun ij => ?_⟩
  have hij := finiteLocallyConstant_on_affineFactorPiece q C ij.1.down
    (S ij.1.down) (hS ij.1.down) ij.2
  let ebase :
      (smallEtalePullback V.1.ι).obj ((smallEtalePullback f).obj F) ≅
        (smallEtalePullback q).obj F :=
    ((smallEtalePullbackComp V.1.ι f).app F).symm
  exact (isFiniteLocallyConstant_iso
    ((smallEtalePullback (R.map ij)).mapIso ebase)).mpr hij

end FiniteFields.Etale
end

end
