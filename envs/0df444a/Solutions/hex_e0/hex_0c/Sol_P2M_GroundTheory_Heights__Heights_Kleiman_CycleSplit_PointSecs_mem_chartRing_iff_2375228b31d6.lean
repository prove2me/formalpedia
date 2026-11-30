-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_mem_chartRing_iff_2375228b31d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:08:49.71607+00:00
-- url     : https://prove2.me/submissions/788c83d0-0c33-4df5-b872-556cdfc4b75b

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_c5.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_range_le_178b02d29959
import Theorems.hex_08.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chartRing_le_dehomAt_range_796c06df8052

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
theorem _root_.solution (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1) {j : Fin (N + 1)}
    (hj : y j ≠ 0) (I : Chart y) (z : K) : z ∈ chartRing S y I ↔ z ∈ chartRing S y (singleChart hj) := by
  obtain ⟨i, hi⟩ := I.2.1
  have hyi : y i ≠ 0 := (mem_support y).mp (I.2.2 hi)
  refine ⟨fun hz => dehomAt_range_le j hj (chartRing_le_dehomAt_range hdim hj I hz), fun hz => ?_⟩
  exact chartRing_mono (x := y) (I := singleChart hyi) (J := I) (Finset.singleton_subset_iff.mpr hi)
    (dehomAt_range_le i hyi (chartRing_le_dehomAt_range hdim hyi _ hz))
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
