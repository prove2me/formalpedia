-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PivotInvDiag_leadMinor_last_eq_92c50b58839a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:46.858339+00:00
-- url     : https://prove2.me/submissions/2b03d985-23e7-461b-92e6-f7f2cb3c0b83

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_11.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsCusp
import Definitions.hex_13.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_TransposeEqOfPosSemidef
import Definitions.hex_2f.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PPivotInvDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.PivotInvDiag
namespace GroundTheory.Heights₂.Heights.PivotInvDiag
theorem _root_.solution (hLL : LeadMinorLeading.Statement) (hLB : LeadMinorBasic.Statement)
    (d : ℕ) (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    leadMinor S d = (S.submatrix Fin.castSucc Fin.castSucc).det := by
  have h := hLL (d + 1) S d (Nat.le_succ d) d le_rfl
  have hc : (Fin.castLE (Nat.le_succ d) : Fin d → Fin (d + 1)) = Fin.castSucc := by
    funext i; ext; rfl
  rw [hc] at h
  rw [← h]
  exact (hLB d (S.submatrix Fin.castSucc Fin.castSucc)).2.1
end GroundTheory.Heights₂.Heights.PivotInvDiag
