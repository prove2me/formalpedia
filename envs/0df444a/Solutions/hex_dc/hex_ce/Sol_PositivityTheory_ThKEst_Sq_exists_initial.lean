-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sq.exists_initial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:22.737106+00:00
-- url     : https://prove2.me/submissions/4ab8c2b2-b1d4-4268-bf0a-084aab5e5f54

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_d5.hex_f6.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeExp
import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped ENNReal
open MeasureTheory Finset PositivityTheory.ThKEst
namespace PositivityTheory.ThKEst.Sq
theorem _root_.solution {q : ℕ} (P : Fin q → Prop) (hP : ∀ i i', i ≤ i' → P i' → P i) :
    ∃ k ≤ q, ∀ i, P i ↔ i.val < k := by
  classical
  have hex : ∃ k, ∀ h : k < q, ¬ P ⟨k, h⟩ := ⟨q, fun h => absurd h (lt_irrefl q)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex fun h => absurd h (lt_irrefl q), fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra h
    have h' : Nat.find hex ≤ i.val := not_lt.1 h
    exact Nat.find_spec hex (h'.trans_lt i.isLt) (hP _ i h' hi)
  · have := Nat.find_min hex hi
    push Not at this
    exact this.2
end PositivityTheory.ThKEst.Sq
