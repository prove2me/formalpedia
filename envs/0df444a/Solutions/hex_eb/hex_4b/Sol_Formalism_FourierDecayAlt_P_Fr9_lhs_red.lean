-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr9.lhs_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T13:56:02.628535+00:00
-- url     : https://prove2.me/submissions/5bb9852f-6be6-48cd-adb6-1500d5e9fa78

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_9f.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteLevelZeroElement
import Theorems.hex_dc.hex_d4.Thm_Formalism_FourierDecayAlt_P_Fr9_ins_left
import Theorems.hex_17.hex_52.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr9
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
  {r : ℕ}
variable {b : S}
namespace Formalism.FourierDecayAlt.P.Fr9
theorem _root_.solution {F : SlopeTestRemainingChoices S A} (hF : FreeOf b F) {P N Nh : M2 (SlopeTestRemainingChoices S A)} (hP : FreeOf2 b P)
    (hN : d0 F * N = Nh * d0 F) : ins b P * F * ins b N = ins b (P * Nh * d0 F) := by
  rw [mul_assoc, ins_left hF, hN, ← Wd1.ins_mul _ _ _ hP, mul_assoc]
end Formalism.FourierDecayAlt.P.Fr9
