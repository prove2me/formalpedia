-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.WtDet.norm_det_ptMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:18.811325+00:00
-- url     : https://prove2.me/submissions/c55b4419-244e-4591-a549-52cd93b23dbd

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
import Theorems.hex_0a.hex_28.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_norm_det_mono
import Theorems.hex_dd.hex_0a.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_prod_pval
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_35.hex_5d.Thm_Formalism_L2_SG_PtCell_pperm_pperm
import Theorems.hex_e2.hex_41.Thm_Formalism_L2_SG_PtCell_ptMat_eq_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.WtDet
variable {N : ℕ}
variable {K : Type*} [Field K]
open Formalism.L2.SG.PtCell
namespace Formalism.L2.SG.Pf.Carrier.WtDet
theorem _root_.solution {N : ℕ} (γ : Formalism.MainNotions.S.Point ℂ N) :
    ‖(Formalism.MainNotions.S.ptMat γ).det‖ = (γ.1.map fun b => ‖b.1‖ ^ b.2).prod := by
  have hinv : ∀ a, pinv γ (pinv γ a) = a := fun a =>
    Fin.ext (pperm_pperm γ.1 (fun b hb => (γ.2.1 b hb).2) a.val (by rw [γ.2.2]; exact a.isLt))
  rw [ptMat_eq_mono, norm_det_mono _ hinv, Fin.prod_univ_eq_prod_range (fun i => ‖pval γ.1 i‖) N]
  have h := prod_pval γ.1
  rw [γ.2.2] at h
  exact h
end Formalism.L2.SG.Pf.Carrier.WtDet
