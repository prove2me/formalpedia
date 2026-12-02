-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.pp_ev_delta_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:16:19.790302+00:00
-- url     : https://prove2.me/submissions/72740b03-a172-4fe0-b880-d8e93cf48923

import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
import Definitions.hex_a9.hex_59.Def_Development_EtaleCohomology_TateTwists_PpEvDeltaPf
import Theorems.hex_8d.hex_3c.Thm_LateralTheory_EtaleFoundations_etale_chain_cochain_eval_differential_formula_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.pp_ev_delta :=
  LateralTheory.EtaleFoundations.etale_chain_cochain_eval_differential_formula_holds
end LateralTheory.EtaleFoundations
