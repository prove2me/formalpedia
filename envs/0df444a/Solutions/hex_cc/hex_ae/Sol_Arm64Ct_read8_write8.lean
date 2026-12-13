-- Prove2me | solution 1 for Arm64Ct.read8_write8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:53.243163+00:00
-- url     : https://prove2.me/submissions/af839e2f-2ec2-4205-9cf8-9a45dcff1fbe

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem read8_write8_dev : type_of% @Arm64Ct.PartD.read8_write8 := @Arm64Ct.PartD.read8_write8

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  apply Arm64Ct.DevD.read8_write8_dev <;> assumption

end
