-- Prove2me | solution 1 for GlobalTheory.Mean4O.Setup.Core.dualRef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:56:53.347667+00:00
-- url     : https://prove2.me/submissions/c7ce5499-61db-49f7-be7d-374bf37ef68a

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Theorems.hex_20.hex_7a.Thm_GlobalTheory_Mean4O_Setup_Core_referenceMetric_mul_dual_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
namespace Setup.Core
theorem _root_.solution {D : Formalism.BasicNotions.D7} {O : Setup D} (h : O.Core) : O.DualRef :=
  fun c σ _ _ _ hf => h.referenceMetric_mul_dual_eq_one c σ _ hf
end Setup.Core
end GlobalTheory.Mean4O
