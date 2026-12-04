-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.rw_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:38:57.574255+00:00
-- url     : https://prove2.me/submissions/f32f5b56-522e-411e-8b20-e7a3e404b626

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Theorems.hex_c8.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_rdV_van

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {F : B.Mat k r → E'} {U : Set (B.Mat k r)}
    (hU : IsOpen U) (hF : ∀ g ∈ U, F g = 0) (w : List (B.Mat k r)) : ∀ g ∈ U, B.Rw w F g = 0 := by
  induction w with
  | nil => exact hF
  | cons X w ih => exact rdV_van hU ih X
end Formalism.FourierDecayAlt.P.CutMP.JA
