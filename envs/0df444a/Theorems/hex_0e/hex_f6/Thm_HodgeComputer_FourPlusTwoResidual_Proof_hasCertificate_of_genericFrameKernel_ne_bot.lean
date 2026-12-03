-- Prove2me | Theorems.hex_0e.hex_f6.Thm_HodgeComputer_FourPlusTwoResidual_Proof_hasCertificate_of_genericFrameKernel_ne_bot
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.hasCertificate_of_genericFrameKernel_ne_bot
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:06:39.096236+00:00
-- url     : https://prove2.me/theorems/0ef6df0a-953e-5924-87d1-019d9e702a24
-- title:
--   HodgeComputer lemma: hasCertificate of genericFrameKernel ne bot
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.hasCertificate_of_genericFrameKernel_ne_bot` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPillar1.lean

import Definitions.hex_c3.hex_41.Def_HodgeComputerFourPlusTwoResidual
import Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols

theorem HodgeComputer.FourPlusTwoResidual.Proof.hasCertificate_of_genericFrameKernel_ne_bot
    (h : FptSymbols.genericFrameKernel ≠ ⊥) :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.FourPlusTwoResidual.n)
      HodgeComputer.FourPlusTwoResidual.F
      HodgeComputer.FourPlusTwoResidual.A
      HodgeComputer.FourPlusTwoResidual.d
      HodgeComputer.FourPlusTwoResidual.q := by
  sorry
