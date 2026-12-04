-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.det_eight_at_good_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:38:33.240369+00:00
-- url     : https://prove2.me/submissions/7375cacc-8f04-4b99-ae41-448a492139ff

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_d7.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_det_abs
import Theorems.hex_e6.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_monodromy_diagonal_inverse
import Theorems.hex_e2.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_ti_comm
import Theorems.hex_a2.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_l_mul_t22_shift
import Theorems.hex_43.hex_8b.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_D7_modY1__2199499378a6
import Theorems.hex_9e.hex_ec.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_raising_lowering_commutator_alt
import Theorems.hex_f7.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx7_det_abs
import Theorems.hex_2f.hex_d2.Thm_Formalism_FourierDecayAlt_P_Mx7_l_mul_t22_shift
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_Mx7_monodromy_diagonal_inverse
import Theorems.hex_db.hex_60.Thm_Formalism_FourierDecayAlt_P_Mx7_raising_lowering_commutator_alt
import Theorems.hex_05.hex_cc.Thm_Formalism_FourierDecayAlt_P_Mx7_ti_comm
import Theorems.hex_0d.hex_11.Thm_P2M_Formalism_FourierDecayAlt_P_Mx7_modY1__87e636a5f50a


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (hSc : SSScalar) (hSh : SSShift) (hR : RhoUp) (hLF : LevFns) (hLN : LevNab) (hLNs : LevNabs)
    (hSG : StarGens) (hN : NabSS) (hNorm : SSNorm) (hMix : SSMixed) (hCurv : Curvature) (hQN : QQNormal)
    (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (hP : P.OK) (Y : ℂ) (h0 : ∀ π, xC P π Y ≠ 0) (h1 : ∀ π, xC P π (Y + 1) ≠ 0)
    (h2 : ∀ π, xC P π (Y + 1 + 1) ≠ 0) : Det8 P D Y := by
  obtain ⟨a21, a12, a11, _⟩ := hQN P D hP Y h0
  obtain ⟨b21, b12, b11, _⟩ := hQN P D hP (Y + 1) h1
  have a11' : t11 P D Y = qC P Y • ti P D (Y + 1) + t22 P D Y * mA P D Y * lA P D Y := a11 h1
  have b11' : t11 P D (Y + 1) = qC P (Y + 1) • ti P D (Y + 1 + 1) + t22 P D (Y + 1) * mA P D (Y + 1) * lA P D (Y + 1) := b11 h2
  have y3 := raising_lowering_commutator_alt hSc hSh hR hLF hLN hLNs hSG hN hNorm hMix hCurv P D hP (Y + 1)
    (by rw [add_sub_cancel_right]; exact h0) h1 h2
  rw [add_sub_cancel_right] at y3
  unfold Det8
  rw [a21, a12, a11', b21, b12, b11']
  exact det_abs _ _ _ _ _ _ _ _ _ _ _ (monodromy_diagonal_inverse hLF P D Y h0).1 (monodromy_diagonal_inverse hLF P D Y h0).2 (monodromy_diagonal_inverse hLF P D (Y + 1) h1).1
    (monodromy_diagonal_inverse hLF P D (Y + 1) h1).2 (ti_comm P D _ _) (l_mul_t22_shift hSc hSh hR hLF hLN P D Y h0 h1)
    (modY1' hSc hSh hR hLF hLNs P D Y h0 h1) y3
end Formalism.FourierDecayAlt.P.MAx1.D7
