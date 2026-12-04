-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gr.smSubM_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:47.245069+00:00
-- url     : https://prove2.me/submissions/d4507c9b-a532-41f7-a3e2-23f4519ee44c

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_b8.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGraded
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory NumberField
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gr
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gr
theorem _root_.solution {m m' : ℕ∞} (h : m ≤ m') : smSubM r TT m' ≤ smSubM r TT m := by
  intro f hf
  show ContDiffOn ℝ (smM m) (MA.ext f) (MA.Qset r TT)
  exact (show ContDiffOn ℝ (smM m') (MA.ext f) (MA.Qset r TT) from hf).of_le (WithTop.coe_le_coe.mpr h)
end Formalism.FourierDecayAlt.P.CutMP.Gr
