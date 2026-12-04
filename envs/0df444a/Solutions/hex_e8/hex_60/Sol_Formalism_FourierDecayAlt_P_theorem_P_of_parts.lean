-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.theorem_P_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:43:18.450848+00:00
-- url     : https://prove2.me/submissions/713d39f8-c74d-4557-bf62-ab04a5fd39eb

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.ThmPQOfParts := by
  intro hF hA hG P l L j lam α β Lb c Ntot hH N Y hN hB ε hε
  show cutoffEnergyForm P l j c ε (LE.plus (List.ofFn Y)) = _
  rw [hF P l L j lam α β Lb c Ntot hH N Y hN hB ε hε, hA P l L j lam α β Lb c Ntot hH N Y hN hB ε hε,
    hG P l L j lam α β Lb c Ntot hH N Y hN hB ε hε]
  rfl
end Formalism.FourierDecayAlt.P
