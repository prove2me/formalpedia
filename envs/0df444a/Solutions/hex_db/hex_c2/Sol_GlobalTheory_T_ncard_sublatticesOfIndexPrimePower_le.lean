-- Prove2me | solution 1 for GlobalTheory.T.ncard_sublatticesOfIndexPrimePower_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:46:58.889342+00:00
-- url     : https://prove2.me/submissions/bcc59bca-234f-4818-a053-9ac7e8fe41e0

import Mathlib
import Definitions.hex_f7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NcardSublatticesOfIndexPrimePowerLe
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_11.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NcardSublatticesOfIndexPrimePowerLeStatement
import Theorems.hex_d3.hex_72.Thm_GlobalTheory_SubIdxCount_ncard_subIdx_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (n : ℕ) (L : Lat O K r), ((subIdx n L).ncard : ℝ) ≤ ((n : ℝ) + 1) ^ r * ((qRes O : ℝ) ^ (r - 1)) ^ n := by
  first | exact @GlobalTheory.SubIdxCount.ncard_subIdx_le | exact GlobalTheory.SubIdxCount.ncard_subIdx_le | (intros; apply GlobalTheory.SubIdxCount.ncard_subIdx_le <;> assumption)
end _root_.GlobalTheory.T
