-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.suppLoc_tL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:08.804489+00:00
-- url     : https://prove2.me/submissions/153bc202-e1d5-4140-a77f-97a1997997ba

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_a2.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWaveJc
import Theorems.hex_02.hex_aa.Thm_Formalism_FourierDecayAlt_P_CutSE_suppLoc_EabH
import Theorems.hex_cc.hex_28.Thm_Formalism_FourierDecayAlt_P_CutSE_suppLoc_qminorOp
import Theorems.hex_2d.hex_62.Thm_Formalism_FourierDecayAlt_P_CutSE_suppLoc_chatL
import Theorems.hex_73.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutSE_suppLoc_chat2L
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (i : Fin (r + 1)) (Y : ℂ) (p q : Fin 2) :
    SuppLoc (E := E) (tL k r z z' i Y p q) := by
  have hE : ∀ a b, SuppLoc (E := E) (EH k r a b) := fun a b => suppLoc_EabH _ a b
  intro f g hg
  fin_cases p <;> fin_cases q
  · exact suppLoc_qminorOp hE _ _ _ f g hg
  · show (-(chatL (EH k r) (posL k r i) (uC k r i Y - 1) (fun _ => xv k r z' i) (ybv k r z i) f)) g = 0
    rw [Pi.neg_apply, suppLoc_chatL hE _ _ _ _ f g hg, neg_zero]
  · show (-(chatL (EH k r) (posL k r i) (uC k r i Y) (yv k r z i) (fun _ => xbv k r z' i) f)) g = 0
    rw [Pi.neg_apply, suppLoc_chatL hE _ _ _ _ f g hg, neg_zero]
  · show (-(chat2L (EH k r) (posL k r i) (uC k r i Y - 1) (yv k r z i) (fun _ => xv k r z' i)
        (ybv k r z i) (fun _ => xbv k r z' i) f)) g = 0
    rw [Pi.neg_apply, suppLoc_chat2L hE _ _ _ _ _ _ f g hg, neg_zero]
end Formalism.FourierDecayAlt.P.CutSE
