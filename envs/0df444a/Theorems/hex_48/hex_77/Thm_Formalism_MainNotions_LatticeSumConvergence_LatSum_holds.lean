-- Prove2me | Theorems.hex_48.hex_77.Thm_Formalism_MainNotions_LatticeSumConvergence_LatSum_holds
-- name    : Formalism.MainNotions.LatticeSumConvergence.LatSum_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:52.049+00:00
-- url     : https://prove2.me/theorems/487721a1-5ba7-57fb-ad51-fd4218adf016
-- title:
--   Lattice Sum Convergence: Lat Sum holds
-- statement:
--   The Lattice Sum Convergence construction uses the Lat Sum holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeSumBound.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeSumBound.lean#L8-L9

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedLatticeSum
import Definitions.hex_a2.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeSumConvergence

theorem Formalism.MainNotions.LatticeSumConvergence.LatSum_holds : Formalism.MainNotions.KTwoMinorIntegrality.LatSum := by sorry
