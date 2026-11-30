-- Prove2me | solution 1 for PI.SqPair.LCP.base_lagrangian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T10:29:47.719799+00:00
-- url     : https://prove2.me/submissions/33e49be7-82ed-408e-9aa5-c692f151f374

import Mathlib
import Definitions.hex_53.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_PiNonunit
import Definitions.hex_62.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_PairBaseOfLag
import Definitions.hex_28.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_PlaneIsUnitOfSubOneMem
import Definitions.hex_02.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_HyperbolicPlane
import Theorems.hex_fb.hex_1e.Thm_PI_LocCartanPair_lag_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SqPair PI.SqPair.LCP
namespace PI.SqPair.LCP
theorem _root_.solution : BaseLag := by
  intro R _ _ R₀ _ _ ϖ hI κ _ _ hev A hA
  obtain ⟨θ, hθ⟩ := hI.unr
  exact PI.LocCartanPair.lag_exists hI.fix hθ hev A hA.1 hA.2
end PI.SqPair.LCP
