-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.ptMat_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:17:18.154176+00:00
-- url     : https://prove2.me/submissions/e8a8e18e-d84c-417b-9af2-91398766d840

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_a9.hex_60.Thm_Formalism_L2_SG_Pf_AtPt_pTau_pSig
import Theorems.hex_eb.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_sgF_sgF
import Theorems.hex_36.hex_92.Thm_P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Zero K] {r : ℕ}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution (w : Point K (r + 1)) : (ptMat w).transpose = ptMat w := by
  ext a b
  rw [Matrix.transpose_apply, ptMat_apply', ptMat_apply']
  by_cases h : b = sgF w a
  · rw [if_pos h, if_pos (by rw [h, sgF_sgF]), h]
    exact pTau_pSig w.1 a.val
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', sgF_sgF]))]
end Formalism.L2.SG.Pf.AtPt
