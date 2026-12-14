-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_master_t_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:53.43754+00:00
-- url     : https://prove2.me/submissions/92609db9-a334-4b0f-a2fd-8dd8336abce5

import Definitions.hex_c9.hex_f2.Def_HodgeComputerSSR_Q5Master
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkMasterTChunk (-1) 2 = true := by
  first | rfl | decide
