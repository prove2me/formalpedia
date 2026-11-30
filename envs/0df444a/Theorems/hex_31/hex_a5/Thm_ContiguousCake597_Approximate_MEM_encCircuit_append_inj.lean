-- Prove2me | Theorems.hex_31.hex_a5.Thm_ContiguousCake597_Approximate_MEM_encCircuit_append_inj
-- name    : ContiguousCake597.Approximate.MEM.encCircuit_append_inj
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:52.120952+00:00
-- url     : https://prove2.me/theorems/31a5734d-b5f3-5718-82ed-363b68a674aa
-- title:
--   Concatenated circuit codes are uniquely decodable
-- statement:
--   For circuits $C_1,C_2,C_3,C_4$, if $\mathrm{enc}(C_1)\,\mathrm{enc}(C_2)=\mathrm{enc}(C_3)\,\mathrm{enc}(C_4)$ then $C_1=C_3$ and $C_2=C_4$. That is, the circuit encoding of End-of-Line instances is prefix-free.
-- source:
--   Kawase–Roy–Sanpui, STOC 2027 #597, §2 (PPAD membership of Contiguous-EF, cited); construction after Deng–Qi–Saberi 2012 §3 and Su 1999

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace ContiguousCake597.Approximate.MEM

theorem encCircuit_append_inj (C1 C2 C3 C4 : ConstrSOSP.Circuit)
    (h : ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2 =
      ConstrSOSP.encCircuit C3 ++ ConstrSOSP.encCircuit C4) : C1 = C3 ∧ C2 = C4 := by
  sorry

end ContiguousCake597.Approximate.MEM
