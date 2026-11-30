-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.Ex_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:25:38.342333+00:00
-- url     : https://prove2.me/submissions/e433216f-9695-4092-9c25-70057739f272

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_d9.hex_a9.Thm_Formalism_MainNotions_BridgeCSB_exp_surj
import Theorems.hex_5b.hex_f4.Thm_Formalism_MainNotions_BridgeCSB_Lc_surj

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
theorem _root_.solution {m : Mt k r} (hm : Matrix.of m ∈ Nset k r) : ∃ x, Ex x = m := by
  obtain ⟨X, hX, he⟩ := exp_surj hm
  obtain ⟨x, rfl⟩ := Lc_surj hX
  exact ⟨x, by funext i j; exact congrFun (congrFun he i) j⟩
end Formalism.MainNotions.BridgeCSB
