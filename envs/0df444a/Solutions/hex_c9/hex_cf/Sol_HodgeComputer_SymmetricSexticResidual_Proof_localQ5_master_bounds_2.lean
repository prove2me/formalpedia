-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_master_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:06.1131+00:00
-- url     : https://prove2.me/submissions/154a3f89-9c79-444b-ae4f-6edc0abd2d4a

import Definitions.hex_c9.hex_f2.Def_HodgeComputerSSR_Q5Master
set_option autoImplicit false
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkMasterBounds = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
