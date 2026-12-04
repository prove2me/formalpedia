-- Prove2me | solution 1 for GlobalTheory.FieldPair.TowerTrdeg.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:54:56.087428+00:00
-- url     : https://prove2.me/submissions/1add790d-483f-4ad1-a974-f89254576c5c

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_5a.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_TrdegPf
import Definitions.hex_e3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleTowerTrBasisAppendCoordinates
import Theorems.hex_8a.hex_85.Thm_GlobalTheory_exists_basis_kaehler_of_algebraicIndependent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.TowerTrdeg
namespace GlobalTheory.FieldPair.TowerTrdeg
theorem _root_.solution {K : Type} [Field K] (c : ℂ →+* K) {n : ℕ} (x : Fin n → K) (hx : TrBasis c x) :
    letI := c.toAlgebra
    ∃ b : Module.Basis (Fin n) K Ω[K⁄ℂ], ∀ i, b i = KaehlerDifferential.D ℂ K (x i) := by
  letI := c.toAlgebra
  have hx' : IsTranscendenceBasis ℂ x := hx
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range x)) K := hx'.isAlgebraic_field
  haveI : CharZero (IntermediateField.adjoin ℂ (Set.range x)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  haveI : Algebra.IsSeparable (IntermediateField.adjoin ℂ (Set.range x)) K := inferInstance
  exact exists_basis_kaehler_of_algebraicIndependent hx'.1
end GlobalTheory.FieldPair.TowerTrdeg
