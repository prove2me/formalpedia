-- Prove2me | solution 2 for GlobalTheory.T.isTotallyComplex_of_primitiveRoot_three_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:38:18.995335+00:00
-- url     : https://prove2.me/submissions/460d9b84-65c5-4a83-8824-85245b8d7554

import Mathlib
import Definitions.hex_01.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLe
import Mathlib
import Definitions.hex_ed.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLeStatement
import Theorems.hex_38.hex_17.Thm_GlobalTheory_tcroot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (ζ : K) (m : ℕ), IsPrimitiveRoot ζ m → 3 ≤ m →
    NumberField.IsTotallyComplex K := by
  first | exact @GlobalTheory.tcroot | exact GlobalTheory.tcroot | (intros; apply GlobalTheory.tcroot <;> assumption)
end _root_.GlobalTheory.T
