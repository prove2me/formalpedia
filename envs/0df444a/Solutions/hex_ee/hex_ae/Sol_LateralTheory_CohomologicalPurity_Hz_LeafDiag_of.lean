-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.LeafDiag_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:18.955226+00:00
-- url     : https://prove2.me/submissions/0768c28e-0cd7-4d05-bd25-f4861fa2c459

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_f7.hex_e5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiagPf
import Theorems.hex_eb.hex_05.Thm_LateralTheory_CohomologicalPurity_Hz_DiagPf_diag_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution (hC : LeafComp) (hS : LeafSup) (hQ : LeafCoeq) : LeafDiag :=
  fun A _ I => DiagPf.diag_nonempty hC hS hQ A I
end LateralTheory.CohomologicalPurity.Hz
