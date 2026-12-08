-- Prove2me | solution 3 for ULHC.endCell_mk2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:56.565545+00:00
-- url     : https://prove2.me/submissions/e6e013c7-a995-4e4a-8820-b07cc97ac0fb

import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
import Definitions.hex_ee.hex_47.Def_ULHC_NearCA
set_option autoImplicit true
open ULHC
open Finset
theorem solution (c : Pt) (s : Side) (k : ℕ) : endCell ⟨c, s, k + 2⟩ = cellJ c s (k + 1) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold endCell; try unfold cellJ; first | rfl | omega | ring | norm_num | simp_all | grind)
