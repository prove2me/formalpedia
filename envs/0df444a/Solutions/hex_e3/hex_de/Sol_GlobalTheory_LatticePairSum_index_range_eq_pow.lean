-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.index_range_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:38.588638+00:00
-- url     : https://prove2.me/submissions/7f9843b1-e4b7-4c91-a223-2cf5d5e6b02f

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_34.hex_23.Thm_GlobalTheory_exists_length_eq_and_card_eq_pow_of_isFiniteLength
import Theorems.hex_ce.hex_79.Thm_GlobalTheory_length_quotient_range_mulVecLin_eq_addVal_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)]
namespace GlobalTheory.LatticePairSum
theorem _root_.solution {r : ℕ} (A : Matrix (Fin r) (Fin r) O) (hA : A.det ≠ 0) :
    ∃ n : ℕ, IsDiscreteValuationRing.addVal O A.det = n ∧
      (LinearMap.range A.mulVecLin).toAddSubgroup.index =
        Nat.card (IsLocalRing.ResidueField O) ^ n := by
  have hl := GlobalTheory.length_quotient_range_mulVecLin_eq_addVal_det A
  have hne : Module.length O ((Fin r → O) ⧸ LinearMap.range A.mulVecLin) ≠ ⊤ := by
    rw [hl, ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact hA
  have hfl := Module.length_ne_top_iff.mp hne
  obtain ⟨n, hn, hc⟩ := GlobalTheory.exists_length_eq_and_card_eq_pow_of_isFiniteLength O _ hfl
  exact ⟨n, by rw [← hl, hn], hc⟩
end GlobalTheory.LatticePairSum
