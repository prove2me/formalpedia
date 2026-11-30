-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr7.comm_sc
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T19:59:25.958635+00:00
-- url     : https://prove2.me/submissions/c8dea8a8-ceaa-4a54-bbd1-6678cb2162b0

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_24.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PlusLetterFrameOfData
import Theorems.hex_e1.hex_da.Thm_Formalism_FourierDecayAlt_P_Fr7_comm_dg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr7
open Formalism.FourierDecayAlt.P.Wd1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Fintype S] [DecidableEq S] {a : S}
namespace Formalism.FourierDecayAlt.P.Fr7
theorem _root_.solution {b : SlopeTestRemainingChoices S A} (hb : FreeOf a b) (φ : ℂ) :
    Commute b (ins a !![φ • (1 : SlopeTestRemainingChoices S A), 0; 0, 1]) :=
  comm_dg hb ((Commute.one_right b).smul_right φ) (Commute.one_right b)
end Formalism.FourierDecayAlt.P.Fr7
