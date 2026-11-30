-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.twTi_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:12.866526+00:00
-- url     : https://prove2.me/submissions/421fbe6e-1ce5-4d81-9c70-b1f5ac493439

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Theorems.hex_c7.hex_11.Thm_Formalism_MainNotions_S_Pv_Mom_twT_inv
import Theorems.hex_a8.hex_6d.Thm_Formalism_MainNotions_S_Pv_Mom_twT_mem_UH
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution : twTi k r ∈ UH (Hpk k r) := by
  have h := WeylGroupFacts.uh_inv (k := k) (r := r) twT_mem_UH
  rwa [twT_inv] at h
end Formalism.MainNotions.S.Pv.Mom
