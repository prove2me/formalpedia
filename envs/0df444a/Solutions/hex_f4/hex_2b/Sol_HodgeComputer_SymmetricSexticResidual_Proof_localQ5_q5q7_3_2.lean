-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:47.141953+00:00
-- url     : https://prove2.me/submissions/dd2cc786-73ab-4eb0-bd72-ace3853cf513

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk 6 10 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
