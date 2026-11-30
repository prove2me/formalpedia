-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.frame_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:43:59.550055+00:00
-- url     : https://prove2.me/submissions/0feff7a4-728b-40c9-8387-5e77b865e024

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (L : LevelData A r) (st : Start A) (Y : ℂ) :
    (st.frame : FrameData S A).m L Y = star ((st.frame : FrameData S A).l L (Y - 1)) := by
  unfold FrameData.m FrameData.di FrameData.d
  show 1 * wti L ^ 0 * star ((st.frame : FrameData S A).l L (Y - 1)) * (wt L ^ 0 * 1) = _
  simp only [pow_zero, one_mul, mul_one]
end Formalism.FourierDecayAlt.P.TLA.M2
