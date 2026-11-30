-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.WyKR.kr_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:03:23.29726+00:00
-- url     : https://prove2.me/submissions/d65931d1-8c04-4ee5-81d1-d5a5693bd1a6

import Definitions.hex_ae.hex_39.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
import Definitions.hex_35.hex_27.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CommuteOmTensRho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {X : GMod n}
namespace CompanionTheory.RgExh.Dec.L.WyKR
theorem _root_.solution (k : S7.KG ε) (a b : Fin n) : ‖S7.toMK k a b‖ ≤ 1 := by
  have hu : S7.toMK k ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    (show S7.toMK k ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ _ from k.2).1
  exact entry_norm_bound_of_unitary hu a b
end CompanionTheory.RgExh.Dec.L.WyKR
