-- Prove2me | solution 1 for GlobalTheory.FieldPair.RingEquivTransport.ordQ_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:20.713789+00:00
-- url     : https://prove2.me/submissions/2682c0a8-28b8-4764-b3f9-93c5d356ddbb

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_47.hex_8e.Thm_GlobalTheory_FieldPair_RingEquivTransport_ord_place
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
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
theorem solution (E : Place c) (φ : K →₀ ℚ) :
    (place e he E).ordQ (Finsupp.mapDomain e φ) = E.ordQ φ := by
  change Finsupp.linearCombination ℚ _ (Finsupp.mapDomain e φ) = Finsupp.linearCombination ℚ _ φ
  rw [Finsupp.linearCombination_mapDomain]
  have : ((fun g : K' => ((place e he E).ord g : ℚ)) ∘ e) = fun g => (E.ord g : ℚ) :=
    funext fun g => by simp only [Function.comp, ord_place]
  rw [this]
