-- Prove2me | solution 1 for division_transfer_indices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:08.595617+00:00
-- url     : https://prove2.me/submissions/2953b8c5-8295-4366-8b15-5393ac7f7d7b

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_95.hex_dd.Def_Formalism_PeriodIntegrals_IdxCalc
import Definitions.hex_7c.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_DvTransferIdxOfIdxCalc
import Definitions.hex_0f.hex_68.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvIdxCalc
import Definitions.hex_11.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvTransferIdx
import Theorems.hex_1d.hex_57.Thm_PI_Dv_TIW_dvTransferIdx_of_idxCalc
import Theorems.hex_d4.hex_25.Thm_division_index_calc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : ∃ C : ℝ, PI.Dv.Conclusion4b C := PI.Dv.TIW.dvTransferIdx_of_idxCalc division_index_calc
