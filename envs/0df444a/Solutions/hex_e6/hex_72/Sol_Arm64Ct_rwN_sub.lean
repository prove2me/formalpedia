-- Prove2me | solution 1 for Arm64Ct.rwN_sub
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:48:15.70315+00:00
-- url     : https://prove2.me/submissions/6a9221c9-c4a2-45e0-9790-dbc84e07b9eb

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct



theorem rwN_sub {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem rwN_sub_dev : type_of% @Arm64Ct.PartD.rwN_sub := @Arm64Ct.PartD.rwN_sub

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := by
  apply Arm64Ct.DevD.rwN_sub_dev <;> assumption

end
