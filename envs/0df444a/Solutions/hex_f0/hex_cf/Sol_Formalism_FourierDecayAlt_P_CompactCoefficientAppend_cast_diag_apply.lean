-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CompactCoefficientAppend.cast_diag_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:21:15.549305+00:00
-- url     : https://prove2.me/submissions/b044af91-e22d-460f-a270-e43ce9c2f873

import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_db.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCoefContSupp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CompactCoefficientAppend
namespace Formalism.FourierDecayAlt.P.CompactCoefficientAppend
theorem _root_.solution {m n : ℕ} (e : m = n) (d : Fin m → ℂ) (x : Fin n) :
    (e ▸ d) x = d (Fin.cast e.symm x) := by
  subst e; rfl
end Formalism.FourierDecayAlt.P.CompactCoefficientAppend
