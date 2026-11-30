-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_Wnum_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:18.886541+00:00
-- url     : https://prove2.me/submissions/bf1d7a61-b612-4f3b-b24d-e834acf6adf2

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
open Formalism.HermitianLattices.TraceIntegrality Formalism.LogVandermondeBounds.flipTwoThree
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {n : ℕ} (lam : Fin (n + 1) → ℤ) (h : Antitone lam) : (1 : ℝ) ≤ (Wnum lam : ℝ) := by
  have h0 : lam (Fin.last n) ≤ lam 0 := h (Fin.zero_le _)
  have h0' : (lam (Fin.last n) : ℝ) ≤ lam 0 := by exact_mod_cast h0
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold Wnum
  push_cast
  linarith
end Formalism.MainNotions.flipTwoThree
