-- Prove2me | solution 4 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_master_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:52.551591+00:00
-- url     : https://prove2.me/submissions/635a0260-d60a-4efa-bdb0-fc88b4106a4f

import Definitions.hex_c9.hex_f2.Def_HodgeComputerSSR_Q5Master
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkMasterBounds = true := by
  first | rfl | decide
