-- Prove2me | solution 1 for GlobalTheory.SqDecFinite.exists_algHom_finite
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:40:25.743377+00:00
-- url     : https://prove2.me/submissions/e3d96db0-e633-4d3e-9b1d-631043bc0ba2

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFinitelyGeneratedStatement
import Definitions.hex_a6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionBaseChangeAlgebraMapStatement
import Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.SqDecFinite
theorem _root_.solution (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) (hR : R.FG) :
    ∃ (k₁ : Type) (_ : Field k₁) (_ : Algebra k k₁) (_ : FiniteDimensional k k₁), Nonempty (R →ₐ[k] k₁) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  haveI := hm
  letI := Ideal.Quotient.field m
  have : Algebra.FiniteType k R := (Subalgebra.fg_iff_finiteType R).mp hR
  have : Algebra.FiniteType k (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  exact ⟨R ⧸ m, inferInstance, inferInstance, inferInstance, ⟨Ideal.Quotient.mkₐ k m⟩⟩
