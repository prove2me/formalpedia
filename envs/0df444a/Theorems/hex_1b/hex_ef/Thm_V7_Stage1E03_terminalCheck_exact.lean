-- Prove2me | Theorems.hex_1b.hex_ef.Thm_V7_Stage1E03_terminalCheck_exact
-- name    : V7.Stage1E03.terminalCheck_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:32:50.416082+00:00
-- url     : https://prove2.me/theorems/1bef57bb-e9b9-4a6e-8b33-78283d5d123a
-- title:
--   Stage1 E03: terminal Check exact
-- statement:
--   The Stage1 E03 construction uses the terminal Check exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L25-L27
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L25-L27

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.terminalCheck_exact (oracle : PairOracle d) (x y : Point d) :
    terminalCheck (oracle.observe x) (oracle.observe y) =
      exactGuardCheck .terminalDescent oracle x y := by sorry
