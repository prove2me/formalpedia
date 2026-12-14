-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_master_t_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:53.225922+00:00
-- url     : https://prove2.me/submissions/d57a5a81-3f51-47c5-99a9-43e66d9215cb

import Definitions.hex_c9.hex_f2.Def_HodgeComputerSSR_Q5Master
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkMasterTChunk (9) 2 = true := by
  first | rfl | decide
