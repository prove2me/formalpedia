-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.keyS_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T18:28:25.062158+00:00
-- url     : https://prove2.me/submissions/8cf1df0f-d1e1-4563-b8d7-0c2e54fd8d63

import Definitions.hex_89.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AAvCongr
import Definitions.hex_94.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstExpansionIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem _root_.solution (k r : ℕ) : Function.Injective (keyS k r) := by
  intro p q hpq
  apply Fin.ext
  have hp := p.isLt
  have hq := q.isLt
  unfold keyS at hpq
  split_ifs at hpq <;> omega
end Formalism.FourierDecayAlt.P.SignAntidiagonal
