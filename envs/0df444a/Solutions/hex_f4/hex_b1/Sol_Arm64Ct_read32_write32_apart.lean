-- Prove2me | solution 1 for Arm64Ct.read32_write32_apart
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:20.308958+00:00
-- url     : https://prove2.me/submissions/52f8f9ce-e27a-4a4d-bb96-684903e15628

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

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write32_off (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Off x a 4) :
    (m.write32 a v).read8 x = m.read8 x := by
  unfold Mem.write32
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

theorem read32_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 4 a 4) :
    (m.write32 a v).read32 x = m.read32 x :=
  read32_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem read32_write32_apart_dev : type_of% @Arm64Ct.PartD.read32_write32_apart := @Arm64Ct.PartD.read32_write32_apart

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 4 a 4) :
    (m.write32 a v).read32 x = m.read32 x := by
  apply Arm64Ct.DevD.read32_write32_apart_dev <;> assumption

end
