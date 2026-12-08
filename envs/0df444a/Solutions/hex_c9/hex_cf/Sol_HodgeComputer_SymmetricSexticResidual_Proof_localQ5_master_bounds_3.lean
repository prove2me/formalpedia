-- Prove2me | solution 3 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_master_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:33:53.717856+00:00
-- url     : https://prove2.me/submissions/aefbaa9f-3eb6-4758-9f7d-31734b41a67e

import Definitions.hex_c9.hex_f2.Def_HodgeComputerSSR_Q5Master
set_option autoImplicit false
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkMasterBounds = true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold SymmetricSexticResidual.LocalResidueQ5.checkMasterBounds; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
