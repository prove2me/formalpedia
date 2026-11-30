-- Prove2me | solution 1 for GlobalTheory.T.card_filter_abs_le_jT2_eq_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:37.709131+00:00
-- url     : https://prove2.me/submissions/f4caeb5e-74cc-45f6-87b3-cf62317d287c

import Mathlib
import Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSmallTwistedDualJumpsEqRank
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSmallTwistedDualJumpsEqRankStatement
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_HTW_card_small_twistedDualJumps_eq_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Ranks} (P : HCParam R) (j : Fin R.m) (s : Bool) (η : ℝ), (∀ i, 0 ≤ P.v i) → (∀ i, |((P.b i - P.e j : ℚ) : ℝ)| ≤ η) → ((⌊η⌋₊ + R.t + 2 : ℕ) : ℤ) < szT P j s → ((jT2 P j s).filter fun u : ℤ => |u| ≤ ((⌊η⌋₊ + R.t + 2 : ℕ) : ℤ)).card = R.m := by
  first | exact @GlobalTheory.HTW.card_small_twistedDualJumps_eq_rank | exact GlobalTheory.HTW.card_small_twistedDualJumps_eq_rank | (intros; apply GlobalTheory.HTW.card_small_twistedDualJumps_eq_rank <;> assumption)
end _root_.GlobalTheory.T
