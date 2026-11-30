-- Prove2me | solution 1 for Formalism.BasicNotions.Ranks.NF_le_two_mul_t_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:26:55.58389+00:00
-- url     : https://prove2.me/submissions/aa7e626d-989f-4ac8-8ac5-899790c60871

import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Theorems.hex_38.hex_b8.Thm_Formalism_BasicNotions_Ranks_NF_le
import Theorems.hex_9d.hex_0c.Thm_Formalism_BasicNotions_Ranks_N_le_t_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace Ranks
theorem _root_.solution (R : Ranks) : R.NF ≤ 2 * R.t ^ 2 :=
  le_trans R.NF_le (Nat.mul_le_mul_left _ R.N_le_t_sq)
end Ranks
end Formalism.BasicNotions
