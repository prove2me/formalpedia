-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.cross_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:01:50.012623+00:00
-- url     : https://prove2.me/submissions/a010a769-b15b-4160-947e-f6420d7bed5f

import Mathlib
import Definitions.hex_cb.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CjTFromBlocks
import Definitions.hex_44.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetEqLeadMinorE
import Theorems.hex_c6.hex_67.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_ld_eq_leadMinorE
import Theorems.hex_ab.hex_15.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_det_eq_leadMinorE
import Theorems.hex_06.hex_d4.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_cross_of_kind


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.PCount
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution {w w' : Point D.host.E (D.R.rS + 1)} {Z Z' : PairVal.MatR D} (hk : kind w = kind w')
    (hZ : AtMat w Z) (hZ' : AtMat w' Z') : Cross Z Z' := by
  unfold Cross
  rw [ld_eq_leadMinorE, ld_eq_leadMinorE, det_eq_leadMinorE, det_eq_leadMinorE]
  exact cross_of_kind hk hZ hZ'
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
