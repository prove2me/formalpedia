-- Prove2me | solution 1 for GlobalTheory.UltrametricUnitNorm.norm_add_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:46.295148+00:00
-- url     : https://prove2.me/submissions/48b2ce30-796f-432c-bad7-27617779933b

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_87.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormSubLtOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricUnitNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.UltrametricUnitNorm
theorem _root_.solution {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
end GlobalTheory.UltrametricUnitNorm
