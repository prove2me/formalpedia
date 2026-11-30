-- Prove2me | solution 1 for Scott1982.Factoid84.flatRel_of_mem_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:29:25.090746+00:00
-- url     : https://prove2.me/submissions/63bb0e95-8417-454f-a925-30591d06a1bb

import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_ca.hex_85.Def_Scott1982_Factoid84

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open InfoSys
open ApproximableMap
open Scott1982.Factoid84
namespace Scott1982.Factoid84
theorem _root_.solution {u v : Finset ℕ} (h : 1 ∈ u) : flatRel u v :=
  Or.inl h
end Scott1982.Factoid84
