-- Prove2me | solution 1 for GlobalTheory.SOrb.CCBridge.opn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:48.882047+00:00
-- url     : https://prove2.me/submissions/30bcef6c-68f8-4f09-8ebf-8f7e7cfa9e24

import Mathlib
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EnvOfMat
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpnFrobCompare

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
open GlobalTheory GlobalTheory.SOrb GlobalTheory.SOrb.CCBridge
open Formalism.REAL Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
namespace GlobalTheory.SOrb.CCBridge
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : opn g = ‖opEquiv n g‖ := rfl
end GlobalTheory.SOrb.CCBridge
