-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_consZero_zero_4593d90907d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:21:56.894498+00:00
-- url     : https://prove2.me/submissions/1933d220-32ec-411e-8707-3d9f95a31251

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {r : ℕ} (y : Fin r → 𝓞 K) : consZero r y 0 = 0 := rfl
end GroundTheory.Heights₂.Heights
