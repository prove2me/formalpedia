-- Prove2me | solution 1 for O3.finiteDataOGMGTrace_final_iterate_queried
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:58:42.637799+00:00
-- url     : https://prove2.me/submissions/37448a47-b1b1-467b-a1c4-1197df959ec3

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d n : ℕ}
    (hn : 1 ≤ n) (oracle : PairOracle d) (newIterates : Fin n → Vec d)
    (terminalDescent : Vec d) :
    WasQueried (finiteDataOGMGTrace oracle newIterates terminalDescent)
      (newIterates ⟨n - 1, Nat.sub_lt (by omega) (by omega)⟩) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) (by omega)⟩
  refine ⟨oracle.observe (newIterates last), ?_, rfl⟩
  rw [finiteDataOGMGTrace, List.mem_append]
  left
  apply List.mem_map.mpr
  exact ⟨last, List.mem_finRange last, rfl⟩
end O3
