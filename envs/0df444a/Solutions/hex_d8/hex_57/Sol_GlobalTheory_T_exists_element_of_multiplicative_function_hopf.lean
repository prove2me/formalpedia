-- Prove2me | solution 1 for GlobalTheory.T.exists_element_of_multiplicative_function_hopf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:39:09.644726+00:00
-- url     : https://prove2.me/submissions/ea2c6af9-8992-49c0-8176-a1e95ae5a426

import Mathlib
import Definitions.hex_c4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrouplikeOfMultiplicativeFunctionHopf
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_af.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrouplikeOfMultiplicativeFunctionHopfStatement
import Theorems.hex_5e.hex_09.Thm_GlobalTheory_HopfPoints_exists_element_eval_eq_character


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (A : Type) [CommRing A] [HopfAlgebra R A] [IsCocomm R A] [Module.Finite R A] [Module.Projective R A] (χ : (A →ₐ[R] K) → K), (∀ x y z : A →ₐ[R] K, toConv z = toConv x * toConv y → χ z = χ x * χ y) → (∀ x, χ x ≠ 0) → ∃ a : A, ∀ x : A →ₐ[R] K, x a = χ x := by
  first | exact @GlobalTheory.HopfPoints.exists_element_eval_eq_character | exact GlobalTheory.HopfPoints.exists_element_eval_eq_character | (intros; apply GlobalTheory.HopfPoints.exists_element_eval_eq_character <;> assumption)
end _root_.GlobalTheory.T
