-- Prove2me | solution 1 for P2M_Erdos1219_Ctx___lt_lam_02132eacf1ef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:49:24.561949+00:00
-- url     : https://prove2.me/submissions/f884c447-61f7-429f-86b2-19c8a38c2249

import Definitions.hex_54.hex_44.Def_Erdos1219_Defs
import Definitions.hex_db.hex_50.Def_Erdos1219_CardinalLemmas
import Definitions.hex_a6.hex_2e.Def_Erdos1219_Ramsey
import Definitions.hex_66.hex_37.Def_Erdos1219_UnbalancedErdosRado
import Definitions.hex_86.hex_7e.Def_Erdos1219_Canonization
import Theorems.hex_d7.hex_1f.Thm_Erdos1219_le_two_pow_self


set_option autoImplicit false
open Cardinal Ordinal Function
open Erdos1219
universe u
open Erdos1219.Ctx
variable {V : Type u} (S : Ctx V)
namespace Erdos1219.Ctx
theorem _root_.solution (k : ℕ) : S.μ k < S.lam k :=
  le_two_pow_self.trans_lt (S.two_pow_lt_lam k)
end Erdos1219.Ctx
