-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.alphaQ_put
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:15.053865+00:00
-- url     : https://prove2.me/submissions/2f5a7311-0f91-4959-bf86-143d2edb9366

import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
import Definitions.hex_8e.hex_b2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_OneEntryMem
import Theorems.hex_8d.hex_4a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_ent_putL
import Theorems.hex_17.hex_a8.Thm_Formalism_L2_PairingIndexBounds_Eq_J_form_put

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Ker
variable {n : Type} [Fintype n] [DecidableEq n] {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (c : ℝ) (L : PeriodPair) (k : Fin N' × Fin N) (x : n → ℂ) :
    alphaQ c (formV (Formalism.L2.Th1.F.area L) n N N') (putL n N N' k x) = alphaQ c (matH (hOne L n)) x := by
  unfold alphaQ qOf
  rw [form_put, ent_putL, if_pos rfl]
end Formalism.L2.PairingIndexBounds.Eq.J
