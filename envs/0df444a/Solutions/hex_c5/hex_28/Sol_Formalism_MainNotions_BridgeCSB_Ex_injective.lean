-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.Ex_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:00:27.710729+00:00
-- url     : https://prove2.me/submissions/a8dd4ba0-0512-4688-af92-26f4f4894b74

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_cf.hex_64.Thm_Formalism_MainNotions_BridgeCSB_exp_injOn
import Theorems.hex_9a.hex_74.Thm_Formalism_MainNotions_BridgeCSB_Lc_injective
import Theorems.hex_03.hex_4b.Thm_Formalism_MainNotions_BridgeCSB_of_Ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : Function.Injective (Ex (k := k) (r := r)) := by
  intro x y h
  have h' : NormedSpace.exp (Lc x) = NormedSpace.exp (Lc (k := k) (r := r) y) := by
    rw [← of_Ex, ← of_Ex, h]
  exact Lc_injective (exp_injOn (Lc_mem x).1 (Lc_mem y).1 h')
end Formalism.MainNotions.BridgeCSB
