-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.rules_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:07:59.047436+00:00
-- url     : https://prove2.me/submissions/c9a43875-376d-47fe-bc02-8f6fe13f2511

import Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_6d.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesEq
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_b5.hex_d8.Thm_Formalism_FourierDecayAlt_P_PBH_psi_castM
import Theorems.hex_a0.hex_60.Thm_Formalism_FourierDecayAlt_P_PBQ_domP_N_mul
import Theorems.hex_12.hex_74.Thm_Formalism_FourierDecayAlt_P_PBQ_minorDomain_mul_unipotent
import Theorems.hex_d2.hex_a9.Thm_Formalism_FourierDecayAlt_P_PBQ_nL_castM
import Theorems.hex_40.hex_95.Thm_Formalism_FourierDecayAlt_P_PBQ_nL_mem
import Theorems.hex_2c.hex_59.Thm_Formalism_FourierDecayAlt_P_PBQ_pbF_left_rn
import Theorems.hex_ad.hex_46.Thm_Formalism_FourierDecayAlt_P_PBQ_pbF_right
import Theorems.hex_a7.hex_c3.Thm_Formalism_FourierDecayAlt_P_PBQ_psi_castM
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBQ
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : CutHB.RulesEq := by
  intro Wp Wq _ _ _ _ _ _ P p F j hj _hF
  refine ⟨fun g hg m hm => ⟨minorDomain_mul_unipotent p.T.base j hg.2 hm, ?_⟩,
    fun g hg a => ⟨domP_N_mul p.T.base j hg.2 (nL_mem hj a), ?_⟩⟩
  · exact pbF_right _ _ _ F g m hm
  · show pbF (p.T.bs j) p.T.base _ F (LevelPointCoordinates.nL P.k P.r j hj a * g) =
      psi P.k P.r p.T.base.z cStd (LevelPointCoordinates.nL P.k P.r j hj a) • pbF (p.T.bs j) p.T.base _ F g
    rw [nL_castM hj a, pbF_left_rn p.T.base _ (p.T.bs j).z_mem F (cL a, 0) g,
      psi_castM _ (p.T.bs j).z p.T.base.z (p.T.z_lev j (by omega))]
end Formalism.FourierDecayAlt.P
