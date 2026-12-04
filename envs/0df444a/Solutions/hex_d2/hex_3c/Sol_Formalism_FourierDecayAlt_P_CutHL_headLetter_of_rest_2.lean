-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutHL.headLetter_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:12:30.597938+00:00
-- url     : https://prove2.me/submissions/c30d24d6-e941-4852-8d40-9471cfd904b4

import Definitions.hex_7f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLNf
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Definitions.hex_83.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLAsm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ce.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutHL_headLetter_of_open
import Theorems.hex_4f.hex_10.Thm_Formalism_FourierDecayAlt_P_CutHL_frozen_X_identity
import Theorems.hex_03.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutHL_frozen_V_identity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
theorem solution (hL : LeftActionRuleAtBasePoint) (hT : TorusDirectionAtBasePoint) (hSL : ConjugateActionRuleAtBasePoint) (hST : ConjugateTorusDirectionAtBasePoint)
    (hPP : PlusPosOfParts) (hPZ : PlusZeroOfParts) (hMP : MinusPosOfParts) (hMZ : MinusZeroOfParts) :
    LevelPointCoordinates.HeadLetter := by
  exact Formalism.FourierDecayAlt.P.CutHL.headLetter_of_open (hL) (hT) (hSL) (hST) (Formalism.FourierDecayAlt.P.CutHL.frozen_X_identity) (Formalism.FourierDecayAlt.P.CutHL.frozen_V_identity) (hPP) (hPZ) (hMP) (hMZ)
