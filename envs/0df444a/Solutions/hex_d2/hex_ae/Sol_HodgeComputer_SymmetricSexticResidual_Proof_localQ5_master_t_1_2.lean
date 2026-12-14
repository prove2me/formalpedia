-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_master_t_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:53.555583+00:00
-- url     : https://prove2.me/submissions/3d0ca1ce-da14-48a8-96eb-7c609f176ff4

import Definitions.hex_c9.hex_f2.Def_HodgeComputerSSR_Q5Master
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkMasterTChunk (-7) 2 = true := by
  first | rfl | decide
