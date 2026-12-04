-- Prove2me | solution 1 for GlobalTheory.IntComb.dotForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:30:11.22309+00:00
-- url     : https://prove2.me/submissions/3442da4b-8534-420b-a8e7-f5e7934a522d

import Mathlib
import Definitions.hex_f5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantDistributionCharacters
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoisson

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.IntComb
namespace GlobalTheory.IntComb
theorem _root_.solution (n : ℕ) (x y : Fin n → ℝ) : dotForm n x y = ∑ i, x i * y i := rfl
end GlobalTheory.IntComb
