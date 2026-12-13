-- Prove2me | solution 1 for Q794N.rows_sub1_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:59.631029+00:00
-- url     : https://prove2.me/submissions/475cd70e-1bfd-4990-a57b-c33c38a21c9e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyRep
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-! ## Slices of memory -/

theorem toNat_append' {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q783.ChNohwTail
/-!
# q783 `ChaCha20_ctr32_nohw`: the loop invariants and the tail (`0x10092c4`)

Both are stated on register and stack contents only (`LH`, `TL`), so the NEON function, which
branches to `0x1009018` (at `0x100ab34`) and to `0x10092c4` (at `0x10098d0`), can reuse them.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem initState_eq (K N : List (BitVec 8)) (c : BitVec 32) : initState K c N =
    [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32, leWord K 0, leWord K 1, leWord K 2,
      leWord K 3, leWord K 4, leWord K 5, leWord K 6, leWord K 7, c, leWord N 0, leWord N 1,
      leWord N 2] := rfl

end Q783.ChN
end

section
-- module Solutions.Q809L.Q794N.Vec
/-!
# q794n: 128-bit vector registers as four 32-bit lanes

`ln x j` is lane `j` of `x`, `P4 a b c d` the vector with lanes `a b c d`. The vector operations of
`ChaCha20_ctr32_neon` / `ChaCha20_512_neon` in lane form, and their `execInstPure` equations on the
`Vw`/`mk` view.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem toNat_P4 (a b c d : BitVec 32) :
    (P4 a b c d).toNat = a.toNat + 2 ^ 32 * b.toNat + 2 ^ 64 * c.toNat + 2 ^ 96 * d.toNat := by
  simp only [P4, toNat_append']; omega

theorem toNat_ln (x : BitVec 128) (j : Nat) : (ln x j).toNat = x.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  simp [ln, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

@[simp] theorem ln_P4_0 (a b c d : BitVec 32) : ln (P4 a b c d) 0 = a := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_1 (a b c d : BitVec 32) : ln (P4 a b c d) 1 = b := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_2 (a b c d : BitVec 32) : ln (P4 a b c d) 2 = c := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_3 (a b c d : BitVec 32) : ln (P4 a b c d) 3 = d := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega

/-! ## Lane extraction from the semantics' masks and shifts -/

/-! ## The lane-wise operations -/

/-! ## `execInstPure` in lane form -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Thread
/-!
# q794n: one NEON thread of four row vectors computes ChaCha double rounds

A thread holds the rows `A B C D` of a ChaCha state (lane `j` of row `r` is word `4 r + j`) and a
scratch register `T`. `half` is the column (or diagonal) round on all four lanes at once; the `ext`s
between rotate the rows so that the second `half` works on the diagonals.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-! ## Lanes of the vector operations -/

theorem four (j : Nat) (hj : j < 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

/-! ## The thread template -/

/-! ## Projecting a block onto the registers of one thread -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Epi5
/-!
# q794n: the 512-byte path's epilogue (`0x100ab38`) and the zero-extended `d8..d15` view

After `ldp d8..d15` the high halves of `v8..v15` are zero. `zx8 E` is `E` with those halves zeroed;
runs from `zx8 E` are runs from `E` (`reach_congr`), and its `Fin` gives `Fin'` for `E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

/-! ## The epilogue -/

/-! ## Flags and lanes -/

theorem ln_vsub (x y : BitVec 128) (j : Nat) (hj : j < 4) : ln (vsub x y) j = ln x j - ln y j := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vsub]

theorem rows_sub1_q809l_oai {A B C D : BitVec 128} {K N : List (BitVec 8)} {ctr : BitVec 32} {a b : Nat}
    (h : rows A B C D = initState K (ctr + BitVec.ofNat 32 a) N) (hb : a = b + 1) :
    rows A B C (vsub D (P4 1#32 0#32 0#32 0#32)) = initState K (ctr + BitVec.ofNat 32 b) N := by
  rw [initState_eq] at h ⊢
  simp only [rows, List.cons.injEq] at h ⊢
  rw [ln_vsub _ _ 0 (by omega), ln_vsub _ _ 1 (by omega), ln_vsub _ _ 2 (by omega), ln_vsub _ _ 3 (by omega)]
  simp only [ln_P4_0, ln_P4_1, ln_P4_2, ln_P4_3, BitVec.sub_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩ := h
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14, h15, trivial⟩
  rw [h12, hb]
  bv_omega

end Q794N
end

theorem solution : type_of% @Q794N.rows_sub1_q809l_oai := @Q794N.rows_sub1_q809l_oai
