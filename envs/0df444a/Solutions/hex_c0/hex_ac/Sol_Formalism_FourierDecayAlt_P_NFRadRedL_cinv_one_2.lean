-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFRadRedL.cinv_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:52.749886+00:00
-- url     : https://prove2.me/submissions/798f1c88-470b-43ff-8c34-2dec30064bbd

import Definitions.hex_8a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedR
import Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.NFRadRedL
theorem _root_.solution : cinv (1 : Q.Mx k r) = 0 := by
  simp [cinv]
end Formalism.FourierDecayAlt.P.NFRadRedL
