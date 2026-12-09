-- Prove2me | solution 1 for MatrixFormsSNFCore.t16_det_s_minus_eigen
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:28:22.099229+00:00
-- url     : https://prove2.me/submissions/3e6fdabe-c1b8-4bf3-ae5a-a4fa480c9de1

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem solution (q : Nat) (hq : q >= 2) :
    (q - 1) >= 1 ∧ q * q >= 4 :=
  ⟨Nat.sub_le_sub_right hq 1, Nat.le_trans (Nat.mul_le_mul_left 2 hq) (Nat.mul_le_mul_right q hq)⟩
