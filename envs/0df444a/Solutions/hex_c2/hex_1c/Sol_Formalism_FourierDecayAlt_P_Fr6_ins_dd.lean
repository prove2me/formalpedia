-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.ins_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:06.465485+00:00
-- url     : https://prove2.me/submissions/a7a39422-3dec-46f0-82d5-bf4c99efa372

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_62.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr6_d0_eq
import Theorems.hex_2a.hex_de.Thm_Formalism_FourierDecayAlt_P_Wd1_insert_diagonal_extract


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {A S : Type} [Ring A] [Algebra ℂ A] [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Fr6
theorem _root_.solution (a : S) (b : SlopeTestRemainingChoices S A) : ins a !![b, 0; 0, b] = b := by
  rw [← d0_eq]; exact Wd1.insert_diagonal_extract a b
end Formalism.FourierDecayAlt.P.Fr6
