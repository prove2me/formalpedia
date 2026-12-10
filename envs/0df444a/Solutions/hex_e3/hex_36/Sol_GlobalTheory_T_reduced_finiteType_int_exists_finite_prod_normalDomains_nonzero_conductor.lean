-- Prove2me | solution 1 for GlobalTheory.T.reduced_finiteType_int_exists_finite_prod_normalDomains_nonzero_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:12.362329+00:00
-- url     : https://prove2.me/submissions/2d9612b7-8954-4fa3-9a53-8720e6dd94a1

import Mathlib
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteTypeIntFiniteIndexProdNormalDomains
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_46.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteTypeIntFiniteIndexProdNormalDomainsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] [IsReduced R] [Nontrivial R], ∃ (n : ℕ) (D : Fin n → Type) (_ : ∀ i, CommRing (D i)) (_ : ∀ i, Algebra R (D i)), (∀ i, IsDomain (D i) ∧ IsIntegrallyClosed (D i) ∧ Module.Finite R (D i)) ∧ Function.Injective (algebraMap R (∀ i, D i)) ∧ ∃ a : R, a ≠ 0 ∧ ∀ r : (∀ i, D i), ∃ y : R, algebraMap R (∀ i, D i) y = algebraMap R (∀ i, D i) a * r := by
  first | exact @GlobalTheory.ReducedNormalisation.exists_finiteIndex_prod_normalDomains | exact GlobalTheory.ReducedNormalisation.exists_finiteIndex_prod_normalDomains | (intros; apply GlobalTheory.ReducedNormalisation.exists_finiteIndex_prod_normalDomains <;> assumption)
end _root_.GlobalTheory.T
