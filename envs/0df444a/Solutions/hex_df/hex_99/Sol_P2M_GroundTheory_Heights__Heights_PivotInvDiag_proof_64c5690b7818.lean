-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PivotInvDiag_proof_64c5690b7818
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:51.915205+00:00
-- url     : https://prove2.me/submissions/2c009161-a812-4f88-b78b-1fde1fd3e078

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_11.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsCusp
import Definitions.hex_13.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_TransposeEqOfPosSemidef
import Definitions.hex_2f.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PPivotInvDiag
import Theorems.hex_d0.hex_17.Thm_P2M_GroundTheory_Heights__Heights_PivotInvDiag_leadMinor_last_eq_92c50b58839a
import Theorems.hex_49.hex_95.Thm_P2M_GroundTheory_Heights__Heights_PivotInvDiag_adjugate_last_last_a83b68546b0b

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
namespace GroundTheory.Heights₂.Heights
namespace PivotInvDiag
theorem _root_.solution (hLL : LeadMinorLeading.Statement) (hLB : LeadMinorBasic.Statement) :
    PivotInvDiag.Statement := by
  intro d S hS
  obtain ⟨-, hdet, hpos⟩ := hLB (d + 1) S
  have hm : 0 < leadMinor S d := hpos hS d (Nat.le_succ d)
  have hD : 0 < leadMinor S (d + 1) := hpos hS (d + 1) le_rfl
  rw [hdet] at hD
  have hmin := PivotInvDiag.leadMinor_last_eq hLL hLB d S
  unfold pivot
  rw [hdet, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    PivotInvDiag.adjugate_last_last, ← hmin, smul_eq_mul]
  field_simp
end PivotInvDiag
end GroundTheory.Heights₂.Heights
