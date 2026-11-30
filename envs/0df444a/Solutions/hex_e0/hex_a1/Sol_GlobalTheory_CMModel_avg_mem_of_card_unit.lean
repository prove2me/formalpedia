-- Prove2me | solution 1 for GlobalTheory.CMModel.avg_mem_of_card_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:31:03.80077+00:00
-- url     : https://prove2.me/submissions/fdd9c2e6-ac00-4a81-a198-3b3a899544d6

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_e0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSlopeMemStatement
import Definitions.hex_3b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassCoeffsIntegralAverageChangeOfVariable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped BigOperators
open GlobalTheory GlobalTheory.CMModel
namespace GlobalTheory.CMModel
theorem _root_.solution (V : ValuationSubring ℂ) {ι : Type} [Fintype ι] (f : ι → ℂ)
    (hc : V.valuation (Fintype.card ι : ℂ) = 1) (hf : ∀ i, f i ∈ V) :
    (∑ i, f i) / Fintype.card ι ∈ V := by
  rw [div_eq_mul_inv]
  refine V.mul_mem _ _ (sum_mem (S := V) fun i _ => hf i) ?_
  rw [← V.valuation_le_one_iff, map_inv₀, hc, inv_one]
end GlobalTheory.CMModel
