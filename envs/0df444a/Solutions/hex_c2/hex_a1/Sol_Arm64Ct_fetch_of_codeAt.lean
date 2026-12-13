-- Prove2me | solution 1 for Arm64Ct.fetch_of_codeAt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:50:43.007084+00:00
-- url     : https://prove2.me/submissions/b714822f-9b15-4e6e-a178-999697c31002

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
section
section
/-! # Part B of the Arm64Ct proof library: code in memory, lockstep execution. -/

namespace Arm64Ct.PartB

open Arm64 Arm64Ct

/-! ## 3. Code in memory -/

theorem fetch_of_codeAt (prog : Program) {m : Memory} {base : BitVec 64} {code : Nat → BitVec 8}
    {len : Nat} (hc : CodeAt m base code len) (a : BitVec 64) (o : Nat)
    (ha : a = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64) :
    prog.fetchMem m a = decode (codeWord code o) := by
  have e : a.toNat = base.toNat + o := by
    rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = code (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = codeWord code o := by
    unfold Mem.read32 codeWord
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

/-! ## 4. Lockstep execution -/

end Arm64Ct.PartB

end
end

section
section
namespace Arm64Ct.DevB

theorem fetch_of_codeAt_dev : type_of% @Arm64Ct.PartB.fetch_of_codeAt := @Arm64Ct.PartB.fetch_of_codeAt

end Arm64Ct.DevB

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (prog : Program) {m : Memory} {base : BitVec 64} {code : Nat → BitVec 8}
    {len : Nat} (hc : CodeAt m base code len) (a : BitVec 64) (o : Nat)
    (ha : a = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64) :
    prog.fetchMem m a = decode (codeWord code o) := by
  apply Arm64Ct.DevB.fetch_of_codeAt_dev <;> assumption

end
