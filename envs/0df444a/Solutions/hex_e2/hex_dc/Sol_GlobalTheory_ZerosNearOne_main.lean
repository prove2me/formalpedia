-- Prove2me | solution 1 for GlobalTheory.ZerosNearOne.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:41:43.6592+00:00
-- url     : https://prove2.me/submissions/8583a355-d825-4b3f-be8c-0de4b39694b5

import Mathlib
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_5d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DensityAndRegions
import Definitions.hex_39.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsFurther
import Theorems.hex_5c.hex_0d.Thm_GlobalTheory_ZerosNearOne_density_and_regions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ShortIntervalPrimes
open GlobalTheory GlobalTheory.ZerosNearOne
namespace GlobalTheory.ZerosNearOne
theorem _root_.solution : ∃ C1 c : ℝ, 0 < C1 ∧ 0 < c ∧ ∀ D : D7, adm6 D C1 c := by
  obtain ⟨C, c, hC, hc, H⟩ := density_and_regions
  exact ⟨C, c, hC, hc, fun _ => H⟩
end GlobalTheory.ZerosNearOne
