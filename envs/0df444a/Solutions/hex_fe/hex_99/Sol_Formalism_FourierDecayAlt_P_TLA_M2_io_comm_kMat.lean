-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.io_comm_kMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:58:00.807269+00:00
-- url     : https://prove2.me/submissions/e89c71e0-7965-4106-9aaf-20772771122f

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_8c.hex_02.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_comm
import Theorems.hex_c9.hex_1f.Thm_Formalism_FourierDecayAlt_P_Fr10_io_comm
import Theorems.hex_96.hex_df.Thm_Formalism_FourierDecayAlt_P_Fr5_io_comm
import Theorems.hex_92.hex_45.Thm_Formalism_FourierDecayAlt_P_Fr7_io_comm
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_Fr8_io_comm
import Theorems.hex_5f.hex_61.Thm_Formalism_FourierDecayAlt_P_Fr9_io_comm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {st : Start A} {a : A} {M : SlopeTestRemainingChoices S A} (hM : kMat st M) (ha : Cz st a) : Commute (io a) M := by
  unfold Cz kMat at *
  exact io_comm fun i j => (ha _ (hM i j)).symm
end Formalism.FourierDecayAlt.P.TLA.M2
