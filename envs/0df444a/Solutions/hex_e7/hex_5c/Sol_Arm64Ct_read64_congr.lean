-- Prove2me | solution 1 for Arm64Ct.read64_congr
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:48:42.611988+00:00
-- url     : https://prove2.me/submissions/99581909-5c9b-44c8-b352-a432dc52f18b

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem read64_congr_dev : type_of% @Arm64Ct.PartD.read64_congr := @Arm64Ct.PartD.read64_congr

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {m m' : Memory} {P : BitVec 64 → Prop}
    (h : ∀ a, P a → m'.read8 a = m.read8 a) (x : BitVec 64)
    (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  apply Arm64Ct.DevD.read64_congr_dev <;> assumption

end
