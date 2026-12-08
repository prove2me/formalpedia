-- Prove2me | solution 3 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:57:41.953204+00:00
-- url     : https://prove2.me/submissions/910761b5-7f0a-4e74-ae07-ef2a43059611

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk 6 10 = true := by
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
  | (try unfold SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
