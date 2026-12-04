-- Prove2me | solution 1 for GlobalTheory.AbelianPDiv.IsUnivTorsion.pow_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:29.496716+00:00
-- url     : https://prove2.me/submissions/6843f0bf-9253-40b7-a111-878d1b8c5e99

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Theorems.hex_d3.hex_08.Thm_GlobalTheory_AbelianPDiv_IsUnivTorsion_mul_y

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianPDiv
open PDiv
variable {O : Type} [CommRing O] {A : Over (Sp O)} [GrpObj A]
open GlobalTheory.AbelianPDiv.IsUnivTorsion
variable {N : ℕ} {R : Type} [CommRing R] [Algebra O R] {y : SpAlg O R ⟶ A} (h : IsUnivTorsion N y)
  {B : Type} [CommRing B] [Algebra O B]
include h
variable [IsCommMonObj A]
namespace GlobalTheory.AbelianPDiv.IsUnivTorsion
theorem _root_.solution : letI := h.hopfAlgebra; ∀ (φ : WithConv (R →ₐ[O] B)) (k : ℕ),
    spOver (φ ^ k).ofConv ≫ y = (spOver φ.ofConv ≫ y) ^ k := by
  let _ := h.hopfAlgebra
  exact fun φ k => map_pow (MonoidHom.mk' (fun φ : WithConv (R →ₐ[O] B) => spOver φ.ofConv ≫ y) h.mul_y) φ k
end GlobalTheory.AbelianPDiv.IsUnivTorsion
