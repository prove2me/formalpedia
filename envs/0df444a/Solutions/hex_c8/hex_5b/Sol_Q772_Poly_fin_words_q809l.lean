-- Prove2me | solution 1 for Q772.Poly.fin_words_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:14.659008+00:00
-- url     : https://prove2.me/submissions/ac75fddc-a50e-430e-b3c2-cd13f3e46cb8

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Poly1305BoringsslV2Goal.FinArith
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

theorem or_add_lo {a b k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 32) :
    (a ||| b * 2 ^ k % 2 ^ 32) = a + b * 2 ^ k % 2 ^ 32 := by
  have e : b * 2 ^ k % 2 ^ 32 = (b % 2 ^ (32 - k)) <<< k := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 32 = 2 ^ (32 - k) * 2 ^ k by
      rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
  rw [e, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha]
  omega

theorem and_ones_l {x : Nat} (hx : x < 2 ^ 32) : (2 ^ 32 - 1) &&& x = x := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem and_ones_r {x : Nat} (hx : x < 2 ^ 32) : x &&& (2 ^ 32 - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem and_m26_l (x : Nat) : (2 ^ 26 - 1) &&& x = x % 2 ^ 26 := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

set_option maxHeartbeats 4000000 in
/-- The select stage: `h` or `h - p` limb by limb. -/
theorem fin_select (x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    x32 x33 x34 x35 x37 x39 x43 x48 : Nat)
    (b6 : x6 < 2 ^ 26) (b7 : x7 < 2 ^ 32) (b8 : x8 < 2 ^ 26) (b13 : x13 < 2 ^ 26) (b14 : x14 < 2 ^ 26)
    (e15 : x15 = x13 + 5)
    (e16 : x16 = x14 + x15 / 2 ^ 26)
    (e17 : x17 = x6 + x16 / 2 ^ 26)
    (e18 : x18 = x8 + x17 / 2 ^ 26)
    (e19 : x19 = (2 ^ 32 - 2 ^ 26 + x7 % 2 ^ 26 + x18 / 2 ^ 26) % 2 ^ 32)
    (h20 : x20 = x19 % 2 ^ 32 / 2 ^ 31)
    (h21 : x21 = if 2 ^ 31 ≤ x19 % 2 ^ 32 then 2 ^ 32 - 1 else 0)
    (h22 : x22 = (x20 % 2 ^ 32 + 2 ^ 32 - 1) % 2 ^ 32)
    (h23 : x23 = (x21 % 2 ^ 32 &&& x14 % 2 ^ 32))
    (h24 : x24 = (x21 % 2 ^ 32 &&& x6 % 2 ^ 32))
    (h25 : x25 = x22 % 2 ^ 26)
    (h26 : x26 = (x21 % 2 ^ 32 &&& x13 % 2 ^ 32))
    (h27 : x27 = (x21 % 2 ^ 32 &&& x8 % 2 ^ 32))
    (h28 : x28 = (x25 % 2 ^ 32 &&& x16 % 2 ^ 32))
    (h29 : x29 = (x25 % 2 ^ 32 &&& x17 % 2 ^ 32))
    (h30 : x30 = (x25 % 2 ^ 32 &&& x15 % 2 ^ 32))
    (h31 : x31 = (x25 % 2 ^ 32 &&& x18 % 2 ^ 32))
    (h32 : x32 = (x24 % 2 ^ 32 ||| x29 * 2 ^ 0 % 2 ^ 32))
    (h33 : x33 = (x23 % 2 ^ 32 ||| x28 * 2 ^ 0 % 2 ^ 32))
    (h34 : x34 = (x7 % 2 ^ 32 &&& x21 % 2 ^ 32))
    (h35 : x35 = (x26 % 2 ^ 32 ||| x30 * 2 ^ 0 % 2 ^ 32))
    (h37 : x37 = (x27 % 2 ^ 32 ||| x31 * 2 ^ 0 % 2 ^ 32))
    (h39 : x39 = (x22 % 2 ^ 32 &&& x19 % 2 ^ 32))
    (h43 : x43 = x34 % 2 ^ 26)
    (h48 : x48 = (x39 % 2 ^ 32 ||| x43 * 2 ^ 0 % 2 ^ 32)) :
    x35 < 2 ^ 26 ∧ x33 < 2 ^ 26 ∧ x32 < 2 ^ 26 ∧ x37 < 2 ^ 26 ∧ x48 < 2 ^ 26 ∧
    x35 + 2 ^ 26 * x33 + 2 ^ 52 * x32 + 2 ^ 78 * x37 + 2 ^ 104 * x48 =
      (x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26)) % (2 ^ 130 - 5) := by
  simp only [Nat.pow_zero, Nat.mul_one] at h32 h33 h35 h37 h48
  have m : ∀ x : Nat, x < 2 ^ 26 → x % 2 ^ 32 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  rw [m _ b14] at h23; rw [m _ b6] at h24; rw [m _ b13] at h26; rw [m _ b8] at h27
  rw [Nat.mod_eq_of_lt b7] at h34
  have hg : x13 + 5 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) =
      x15 % 2 ^ 26 + 2 ^ 26 * (x16 % 2 ^ 26) + 2 ^ 52 * (x17 % 2 ^ 26) + 2 ^ 78 * (x18 % 2 ^ 26) +
        2 ^ 104 * (x7 % 2 ^ 26 + x18 / 2 ^ 26) := by
    clear * - e15 e16 e17 e18; omega
  by_cases hs : 2 ^ 31 ≤ x19 % 2 ^ 32
  · -- h is below p: keep h
    have hx21 : x21 = 2 ^ 32 - 1 := by rw [h21, if_pos hs]
    have hx20 : x20 = 1 := by clear * - h20 hs; omega
    have hx22 : x22 = 0 := by rw [h22, hx20]; rfl
    have hx25 : x25 = 0 := by rw [h25, hx22]; rfl
    rw [hx21, show (2 ^ 32 - 1) % 2 ^ 32 = 2 ^ 32 - 1 from rfl] at h23 h24 h26 h27 h34
    rw [and_ones_l (by omega)] at h23 h24 h26 h27
    rw [and_ones_r b7] at h34
    rw [hx25, Nat.zero_mod, Nat.zero_and] at h28 h29 h30 h31
    rw [hx22, Nat.zero_mod, Nat.zero_and] at h39
    rw [h28, Nat.zero_mod, Nat.or_zero, h23, m _ b14] at h33
    rw [h29, Nat.zero_mod, Nat.or_zero, h24, m _ b6] at h32
    rw [h30, Nat.zero_mod, Nat.or_zero, h26, m _ b13] at h35
    rw [h31, Nat.zero_mod, Nat.or_zero, h27, m _ b8] at h37
    rw [h39, Nat.zero_mod, Nat.zero_or, h43, h34] at h48
    have h48' : x48 = x7 % 2 ^ 26 := by rw [h48]; omega
    rw [h33, h32, h35, h37, h48']
    clear * - hs e15 e16 e17 e18 e19 b6 b7 b8 b13 b14 hg
    refine ⟨b13, b14, b6, b8, by omega, ?_⟩
    have hlt : x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) < 2 ^ 130 - 5 := by
      omega
    rw [Nat.mod_eq_of_lt hlt]
  · -- h is at least p: take g = h - p
    have hx21 : x21 = 0 := by rw [h21, if_neg hs]
    have hx20 : x20 = 0 := by clear * - h20 hs; omega
    have hx22 : x22 = 2 ^ 32 - 1 := by rw [h22, hx20]; rfl
    have hx25 : x25 = 2 ^ 26 - 1 := by rw [h25, hx22]; rfl
    rw [hx21, Nat.zero_mod, Nat.zero_and] at h23 h24 h26 h27
    rw [hx21, Nat.zero_mod, Nat.and_zero] at h34
    rw [hx25, show (2 ^ 26 - 1) % 2 ^ 32 = 2 ^ 26 - 1 from rfl, and_m26_l] at h28 h29 h30 h31
    rw [hx22, show (2 ^ 32 - 1) % 2 ^ 32 = 2 ^ 32 - 1 from rfl, and_ones_l (Nat.mod_lt _ (by decide))] at h39
    rw [h23, Nat.zero_mod, Nat.zero_or, h28] at h33
    rw [h24, Nat.zero_mod, Nat.zero_or, h29] at h32
    rw [h26, Nat.zero_mod, Nat.zero_or, h30] at h35
    rw [h27, Nat.zero_mod, Nat.zero_or, h31] at h37
    rw [h43, h34, Nat.zero_mod, Nat.zero_mod, Nat.or_zero, h39] at h48
    rw [h33, h32, h35, h37, h48]
    clear * - hs e15 e16 e17 e18 e19 b6 b7 b8 b13 b14 hg
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    have hge : 2 ^ 130 - 5 ≤ x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) := by
      omega
    have hlt : x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) < 2 * (2 ^ 130 - 5) := by
      omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxHeartbeats 4000000 in
/-- The packing stage: limbs to 32-bit words, plus the key with carries. -/
theorem fin_pack (s0 s1 s2 s3 s4 K0 K1 K2 K3 x36 x38 x40 x41 x42 x44 x45 x46 x47 x49 x50 x51 x52 x53 : Nat)
    (C : Bool) (b0 : s0 < 2 ^ 26) (b1 : s1 < 2 ^ 26) (b2 : s2 < 2 ^ 26) (b3 : s3 < 2 ^ 26)
    (b4 : s4 < 2 ^ 26) (bK0 : K0 < 2 ^ 32) (bK1 : K1 < 2 ^ 32) (bK2 : K2 < 2 ^ 32) (bK3 : K3 < 2 ^ 32)
    (h36 : x36 = s2 / 2 ^ 12) (h38 : x38 = s1 / 2 ^ 6)
    (h40 : x40 = s0 + s1 * 2 ^ 26 % 2 ^ 32)
    (h41 : x41 = x36 + s3 * 2 ^ 14 % 2 ^ 32)
    (h42 : x42 = x38 + s2 * 2 ^ 20 % 2 ^ 32)
    (h44 : x44 = (x40 % 2 ^ 32 + K0 % 2 ^ 32) % 2 ^ 32)
    (hC : C = decide (2 ^ 32 ≤ x40 % 2 ^ 32 + K0 % 2 ^ 32))
    (h45 : x45 = (x41 + K2) % 2 ^ 64)
    (h46 : x46 = s3 / 2 ^ 18)
    (h47 : x47 = (x42 + K1 + (if C then 1 else 0)) % 2 ^ 64)
    (h49 : x49 = (x45 + x47 / 2 ^ 32) % 2 ^ 64)
    (h50 : x50 = x46 + s4 * 2 ^ 8 % 2 ^ 32)
    (h51 : x51 = x49 / 2 ^ 32)
    (h52 : x52 = (x50 % 2 ^ 32 + K3 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h53 : x53 = (x52 % 2 ^ 32 + x51 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    let N := s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4 +
      (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3)
    x44 % 2 ^ 32 = N % 2 ^ 32 ∧ x47 % 2 ^ 32 = N / 2 ^ 32 % 2 ^ 32 ∧
      x49 % 2 ^ 32 = N / 2 ^ 64 % 2 ^ 32 ∧ x53 % 2 ^ 32 = N / 2 ^ 96 % 2 ^ 32 := by
  intro N
  have c : (if C then 1 else 0) = (s0 + s1 * 2 ^ 26 % 2 ^ 32 + K0) / 2 ^ 32 := by
    rw [hC, h40]; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
  rw [c, ← h40] at h47
  -- words of the packed value
  have w0 : s0 + s1 * 2 ^ 26 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) % 2 ^ 32 := by
    omega
  have w1 : x38 + s2 * 2 ^ 20 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 32 % 2 ^ 32 := by
    omega
  have w2 : x36 + s3 * 2 ^ 14 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 64 % 2 ^ 32 := by
    omega
  have w3 : x46 + s4 * 2 ^ 8 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 96 % 2 ^ 32 := by
    omega
  rw [← h40] at w0
  rw [← h42] at w1
  rw [← h41] at w2
  rw [← h50] at w3
  obtain ⟨S, hSdef⟩ : ∃ S, S = s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4 := ⟨_, rfl⟩
  rw [← hSdef] at w0 w1 w2 w3
  simp only [N]
  rw [← hSdef]
  have bx40 : x40 < 2 ^ 32 := by omega
  have bx41 : x41 < 2 ^ 32 := by omega
  have bx42 : x42 < 2 ^ 32 := by omega
  have bx50 : x50 < 2 ^ 32 := by omega
  rw [← h40] at c
  clear h36 h38 h40 h41 h42 h46 h50 hC c b0 b1 b2 b3 b4 hSdef
  have hS : S = x40 + 2 ^ 32 * x42 + 2 ^ 64 * x41 + 2 ^ 96 * x50 + 2 ^ 128 * (S / 2 ^ 128) := by
    clear * - w0 w1 w2 w3; omega
  have e47 : x47 = x42 + K1 + (x40 + K0) / 2 ^ 32 := by clear * - h47 bx42 bK1 bx40 bK0; omega
  have e45 : x45 = x41 + K2 := by clear * - h45 bx41 bK2; omega
  have e49 : x49 = x41 + K2 + x47 / 2 ^ 32 := by clear * - h49 e45 e47 bx41 bK2 bx42 bK1 bx40 bK0; omega
  have hN : S + (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3) = x44 % 2 ^ 32 + 2 ^ 32 * (x47 % 2 ^ 32) + 2 ^ 64 * (x49 % 2 ^ 32) + 2 ^ 96 * (x53 % 2 ^ 32) +
      2 ^ 128 * (S / 2 ^ 128 + (x50 + K3 + x49 / 2 ^ 32) / 2 ^ 32) := by
    clear * - hS h44 e47 e49 h51 h52 h53 bx40 bx41 bx42 bx50 bK0 bK1 bK2 bK3
    omega
  rw [hN]
  have ba0 := Nat.mod_lt x44 (show 0 < 2 ^ 32 by decide)
  have ba1 := Nat.mod_lt x47 (show 0 < 2 ^ 32 by decide)
  have ba2 := Nat.mod_lt x49 (show 0 < 2 ^ 32 by decide)
  have ba3 := Nat.mod_lt x53 (show 0 < 2 ^ 32 by decide)
  generalize x44 % 2 ^ 32 = A0 at *
  generalize x47 % 2 ^ 32 = A1 at *
  generalize x49 % 2 ^ 32 = A2 at *
  generalize x53 % 2 ^ 32 = A3 at *
  generalize S / 2 ^ 128 + (x50 + K3 + x49 / 2 ^ 32) / 2 ^ 32 = Z
  clear * - ba0 ba1 ba2 ba3
  refine ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- The straight-line part of `CRYPTO_poly1305_finish`. -/
theorem fin_math (H0 H1 H2 H3 H4 K0 K1 K2 K3 : Nat)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48
      x49 x50 x51 x52 x53 : Nat) (C : Bool)
    (bH0 : H0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (bH1 : H1 < 2 ^ 26) (bH2 : H2 < 2 ^ 26) (bH3 : H3 < 2 ^ 26)
    (bH4 : H4 < 2 ^ 26) (bK0 : K0 < 2 ^ 32) (bK1 : K1 < 2 ^ 32) (bK2 : K2 < 2 ^ 32) (bK3 : K3 < 2 ^ 32)
    (h1 : x1 = (H1 % 2 ^ 32 + H0 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h2 : x2 = H0 % 2 ^ 26)
    (h3 : x3 = (H2 % 2 ^ 32 + x1 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h4 : x4 = x1 % 2 ^ 26)
    (h5 : x5 = (H3 % 2 ^ 32 + x3 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h6 : x6 = x3 % 2 ^ 26)
    (h7 : x7 = (H4 % 2 ^ 32 + x5 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h8 : x8 = x5 % 2 ^ 26)
    (h9 : x9 = x7 % 2 ^ 32 / 2 ^ 26)
    (h10 : x10 = 0xfc000000 + x7 % 2 ^ 26)
    (h11 : x11 = (x9 % 2 ^ 32 + x9 % 2 ^ 32 * 2 ^ 2) % 2 ^ 32)
    (h12 : x12 = (x11 % 2 ^ 32 + x2 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h13 : x13 = x12 % 2 ^ 26)
    (h14 : x14 = (x4 % 2 ^ 32 + x12 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h15 : x15 = (x13 % 2 ^ 32 + 5) % 2 ^ 32)
    (h16 : x16 = (x14 % 2 ^ 32 + x15 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h17 : x17 = (x6 % 2 ^ 32 + x16 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h18 : x18 = (x8 % 2 ^ 32 + x17 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h19 : x19 = (x10 % 2 ^ 32 + x18 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h20 : x20 = x19 % 2 ^ 32 / 2 ^ 31)
    (h21 : x21 = if 2 ^ 31 ≤ x19 % 2 ^ 32 then 2 ^ 32 - 1 else 0)
    (h22 : x22 = (x20 % 2 ^ 32 + 2 ^ 32 - 1) % 2 ^ 32)
    (h23 : x23 = (x21 % 2 ^ 32 &&& x14 % 2 ^ 32))
    (h24 : x24 = (x21 % 2 ^ 32 &&& x6 % 2 ^ 32))
    (h25 : x25 = x22 % 2 ^ 26)
    (h26 : x26 = (x21 % 2 ^ 32 &&& x13 % 2 ^ 32))
    (h27 : x27 = (x21 % 2 ^ 32 &&& x8 % 2 ^ 32))
    (h28 : x28 = (x25 % 2 ^ 32 &&& x16 % 2 ^ 32))
    (h29 : x29 = (x25 % 2 ^ 32 &&& x17 % 2 ^ 32))
    (h30 : x30 = (x25 % 2 ^ 32 &&& x15 % 2 ^ 32))
    (h31 : x31 = (x25 % 2 ^ 32 &&& x18 % 2 ^ 32))
    (h32 : x32 = (x24 % 2 ^ 32 ||| x29 * 2 ^ 0 % 2 ^ 32))
    (h33 : x33 = (x23 % 2 ^ 32 ||| x28 * 2 ^ 0 % 2 ^ 32))
    (h34 : x34 = (x7 % 2 ^ 32 &&& x21 % 2 ^ 32))
    (h35 : x35 = (x26 % 2 ^ 32 ||| x30 * 2 ^ 0 % 2 ^ 32))
    (h36 : x36 = x32 % 2 ^ 32 / 2 ^ 12)
    (h37 : x37 = (x27 % 2 ^ 32 ||| x31 * 2 ^ 0 % 2 ^ 32))
    (h38 : x38 = x33 % 2 ^ 32 / 2 ^ 6)
    (h39 : x39 = (x22 % 2 ^ 32 &&& x19 % 2 ^ 32))
    (h40 : x40 = (x35 % 2 ^ 32 ||| x33 * 2 ^ 26 % 2 ^ 32))
    (h41 : x41 = (x36 % 2 ^ 32 ||| x37 * 2 ^ 14 % 2 ^ 32))
    (h42 : x42 = (x38 % 2 ^ 32 ||| x32 * 2 ^ 20 % 2 ^ 32))
    (h43 : x43 = x34 % 2 ^ 26)
    (h44 : x44 = (x40 % 2 ^ 32 + K0 % 2 ^ 32) % 2 ^ 32)
    (hC : C = decide (2 ^ 32 ≤ x40 % 2 ^ 32 + K0 % 2 ^ 32))
    (h45 : x45 = (x41 + K2) % 2 ^ 64)
    (h46 : x46 = x37 % 2 ^ 32 / 2 ^ 18)
    (h47 : x47 = (x42 + K1 + (if C then 1 else 0)) % 2 ^ 64)
    (h48 : x48 = (x39 % 2 ^ 32 ||| x43 * 2 ^ 0 % 2 ^ 32))
    (h49 : x49 = (x45 + x47 / 2 ^ 32) % 2 ^ 64)
    (h50 : x50 = (x46 % 2 ^ 32 ||| x48 * 2 ^ 8 % 2 ^ 32))
    (h51 : x51 = x49 / 2 ^ 32)
    (h52 : x52 = (x50 % 2 ^ 32 + K3 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h53 : x53 = (x52 % 2 ^ 32 + x51 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    let N := (H0 + 2 ^ 26 * H1 + 2 ^ 52 * H2 + 2 ^ 78 * H3 + 2 ^ 104 * H4) % (2 ^ 130 - 5) +
      (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3)
    x44 % 2 ^ 32 = N % 2 ^ 32 ∧ x47 % 2 ^ 32 = N / 2 ^ 32 % 2 ^ 32 ∧
      x49 % 2 ^ 32 = N / 2 ^ 64 % 2 ^ 32 ∧ x53 % 2 ^ 32 = N / 2 ^ 96 % 2 ^ 32 := by
  intro N
  -- the carry chain, in plain arithmetic
  have e1 : x1 = H1 + H0 / 2 ^ 26 := by clear * - h1 bH0 bH1; omega
  have e3 : x3 = H2 + x1 / 2 ^ 26 := by clear * - h3 e1 bH0 bH1 bH2; omega
  have e5 : x5 = H3 + x3 / 2 ^ 26 := by clear * - h5 e3 e1 bH0 bH1 bH2 bH3; omega
  have e7 : x7 = H4 + x5 / 2 ^ 26 := by clear * - h7 e5 e3 e1 bH0 bH1 bH2 bH3 bH4; omega
  have b7 : x7 < 2 ^ 27 := by clear * - e7 e5 e3 e1 bH0 bH1 bH2 bH3 bH4; omega
  have e9 : x9 = x7 / 2 ^ 26 := by clear * - h9 b7; omega
  have e12 : x12 = 5 * x9 + x2 := by clear * - h11 h12 e9 b7 h2; omega
  have b4 : x4 < 2 ^ 6 ∨ x9 = 0 := by clear * - h4 e1 e3 e5 e7 e9 bH0 bH1 bH2 bH3 bH4; omega
  have b12 : x12 < 2 ^ 27 := by clear * - e12 e9 b7 h2; omega
  have b4' : x4 < 2 ^ 26 := by clear * - h4; omega
  have e14 : x14 = x4 + x12 / 2 ^ 26 := by
    clear * - h14 b12 b4'
    rw [Nat.mod_eq_of_lt (a := x12) (by omega), Nat.mod_eq_of_lt (a := x4) (by omega)] at h14
    omega
  have b14 : x14 < 2 ^ 26 := by clear * - e14 b4 e12 e9 b7 h2 h4; omega
  have e15 : x15 = x13 + 5 := by clear * - h15 h13; omega
  have e16 : x16 = x14 + x15 / 2 ^ 26 := by clear * - h16 e15 h13 b14; omega
  have e17 : x17 = x6 + x16 / 2 ^ 26 := by clear * - h17 e16 e15 h13 b14 h6; omega
  have e18 : x18 = x8 + x17 / 2 ^ 26 := by clear * - h18 e17 e16 e15 h13 b14 h6 h8; omega
  have e19 : x19 = (2 ^ 32 - 2 ^ 26 + x7 % 2 ^ 26 + x18 / 2 ^ 26) % 2 ^ 32 := by
    clear * - h19 h10 e18 e17 e16 e15 h13 b14 h6 h8; omega
  -- the value after the carry chain
  have hval : (x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26)) % (2 ^ 130 - 5) =
      (H0 + 2 ^ 26 * H1 + 2 ^ 52 * H2 + 2 ^ 78 * H3 + 2 ^ 104 * H4) % (2 ^ 130 - 5) := by
    clear * - e1 e3 e5 e7 e9 e12 e14 h13 h2 h4 h6 h8 bH0 bH1 bH2 bH3 bH4; omega
  have b6 : x6 < 2 ^ 26 := by rw [h6]; exact Nat.mod_lt _ (by decide)
  have b8 : x8 < 2 ^ 26 := by rw [h8]; exact Nat.mod_lt _ (by decide)
  have b13 : x13 < 2 ^ 26 := by rw [h13]; exact Nat.mod_lt _ (by decide)
  obtain ⟨s0b, s1b, s2b, s3b, s4b, hsel⟩ := fin_select x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x37 x39 x43 x48 b6 (by omega) b8 b13 b14
    e15 e16 e17 e18 e19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h37 h39 h43 h48
  have m : ∀ x : Nat, x < 2 ^ 26 → x % 2 ^ 32 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  rw [m _ s2b] at h36
  rw [m _ s1b] at h38
  rw [m _ s0b, or_add_lo s0b (by decide)] at h40
  have b36 : x36 < 2 ^ 14 := by rw [h36]; omega
  have b38 : x38 < 2 ^ 20 := by rw [h38]; omega
  rw [m _ s3b] at h46
  have b46 : x46 < 2 ^ 8 := by rw [h46]; omega
  rw [Nat.mod_eq_of_lt (a := x36) (by omega), or_add_lo b36 (by decide)] at h41
  rw [Nat.mod_eq_of_lt (a := x38) (by omega), or_add_lo b38 (by decide)] at h42
  rw [Nat.mod_eq_of_lt (a := x46) (by omega), or_add_lo b46 (by decide)] at h50
  have P := fin_pack x35 x33 x32 x37 x48 K0 K1 K2 K3 x36 x38 x40 x41 x42 x44 x45 x46 x47 x49 x50 x51
    x52 x53 C s0b s1b s2b s3b s4b bK0 bK1 bK2 bK3 h36 h38 h40 h41 h42 h44 hC h45 h46 h47 h49 h50 h51
    h52 h53
  simp only at P
  rw [hsel, hval] at P
  exact P

end Poly1305BoringsslV2.GoalFin
end

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem toNat_zx (x : BitVec 32) : (zx x).toNat = x.toNat := by
  unfold zx
  rw [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem toNat_lo32 (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  unfold lo32
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFinM
/-!
# q772 Poly1305: the final reduction of `finish`, on 32-bit registers
-/

open Arm64 ChachaPolyCt

namespace Q772.Poly

theorem tn_and26 (x : BitVec 32) : (x &&& m26).toNat = x.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and, show m26.toNat = 2 ^ 26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem tn_add (x y : BitVec 32) : (x + y).toNat = (x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) % 2 ^ 32 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

theorem tn_shr (x : BitVec 32) (n : Nat) : (x >>> n).toNat = x.toNat % 2 ^ 32 / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt x.isLt]

theorem tn_shl (x : BitVec 32) (n : Nat) : (x <<< n).toNat = x.toNat * 2 ^ n % 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem tn_and (x y : BitVec 32) : (x &&& y).toNat = (x.toNat % 2 ^ 32 &&& y.toNat % 2 ^ 32) := by
  rw [BitVec.toNat_and, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

theorem tn_or (x y : BitVec 32) : (x ||| y).toNat = (x.toNat % 2 ^ 32 ||| y.toNat % 2 ^ 32) := by
  rw [BitVec.toNat_or, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

theorem tn_asr31 (x : BitVec 32) :
    (x.sshiftRight 31).toNat = if 2 ^ 31 ≤ x.toNat % 2 ^ 32 then 2 ^ 32 - 1 else 0 := by
  rw [Nat.mod_eq_of_lt x.isLt]
  have hx := x.isLt
  have e : x.msb = decide (2 ^ 31 ≤ x.toNat) := by rw [BitVec.msb_eq_decide]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · rw [if_pos h, BitVec.sshiftRight_eq_of_msb_true (by rw [e]; exact decide_eq_true h)]
    have : (~~~x) >>> 31 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_not, Nat.shiftRight_eq_div_pow]
      show _ = 0
      omega
    rw [this]; rfl
  · rw [if_neg h, BitVec.sshiftRight_eq_of_msb_false (by rw [e]; exact decide_eq_false h),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

theorem fin_words_q809l_oai (h0 h1 h2 h3 h4 k0 k1 k2 k3 : BitVec 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x46 x48 x50 x52 x53 : BitVec 32)
    (x45 x47 x49 x51 : BitVec 64) (C : Bool)
    (e1 : x1 = h1 + h0 >>> 26)
    (e2 : x2 = h0 &&& m26)
    (e3 : x3 = h2 + x1 >>> 26)
    (e4 : x4 = x1 &&& m26)
    (e5 : x5 = h3 + x3 >>> 26)
    (e6 : x6 = x3 &&& m26)
    (e7 : x7 = h4 + x5 >>> 26)
    (e8 : x8 = x5 &&& m26)
    (e9 : x9 = x7 >>> 26)
    (e10 : x10 = x7 ||| 0xfc000000#32)
    (e11 : x11 = x9 + x9 <<< 2)
    (e12 : x12 = x11 + x2)
    (e13 : x13 = x12 &&& m26)
    (e14 : x14 = x4 + x12 >>> 26)
    (e15 : x15 = x13 + 5#32)
    (e16 : x16 = x14 + x15 >>> 26)
    (e17 : x17 = x6 + x16 >>> 26)
    (e18 : x18 = x8 + x17 >>> 26)
    (e19 : x19 = x10 + x18 >>> 26)
    (e20 : x20 = x19 >>> 31)
    (e21 : x21 = x19.sshiftRight 31)
    (e22 : x22 = x20 - 1#32)
    (e23 : x23 = x21 &&& x14)
    (e24 : x24 = x21 &&& x6)
    (e25 : x25 = x22 &&& m26)
    (e26 : x26 = x21 &&& x13)
    (e27 : x27 = x21 &&& x8)
    (e28 : x28 = x25 &&& x16)
    (e29 : x29 = x25 &&& x17)
    (e30 : x30 = x25 &&& x15)
    (e31 : x31 = x25 &&& x18)
    (e32 : x32 = x24 ||| x29)
    (e33 : x33 = x23 ||| x28)
    (e34 : x34 = x7 &&& x21)
    (e35 : x35 = x26 ||| x30)
    (e36 : x36 = x32 >>> 12)
    (e37 : x37 = x27 ||| x31)
    (e38 : x38 = x33 >>> 6)
    (e39 : x39 = x22 &&& x19)
    (e40 : x40 = x35 ||| x33 <<< 26)
    (e41 : x41 = x36 ||| x37 <<< 14)
    (e42 : x42 = x38 ||| x32 <<< 20)
    (e43 : x43 = x34 &&& m26)
    (e44 : x44 = x40 + k0)
    (e46 : x46 = x37 >>> 18)
    (e48 : x48 = x39 ||| x43)
    (e50 : x50 = x46 ||| x48 <<< 8)
    (eC : C = decide (2 ^ 32 ≤ x40.toNat + k0.toNat))
    (e45 : x45 = zx x41 + zx k2)
    (e47 : x47 = zx x42 + zx k1 + (if C then 1#64 else 0#64))
    (e49 : x49 = x45 + x47 >>> 32)
    (e51 : x51 = x49 >>> 32)
    (e52 : x52 = x50 + k3)
    (e53 : x53 = x52 + lo32 x51)
    (b0 : h0.toNat < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (b1 : h1.toNat < 2 ^ 26) (b2 : h2.toNat < 2 ^ 26)
    (b3 : h3.toNat < 2 ^ 26) (b4 : h4.toNat < 2 ^ 26) :
    let N := (h0.toNat + 2 ^ 26 * h1.toNat + 2 ^ 52 * h2.toNat + 2 ^ 78 * h3.toNat
        + 2 ^ 104 * h4.toNat) % (2 ^ 130 - 5)
      + (k0.toNat + 2 ^ 32 * k1.toNat + 2 ^ 64 * k2.toNat + 2 ^ 96 * k3.toNat)
    x44.toNat = N % 2 ^ 32 ∧ (lo32 x47).toNat = N / 2 ^ 32 % 2 ^ 32 ∧
      (lo32 x49).toNat = N / 2 ^ 64 % 2 ^ 32 ∧ x53.toNat = N / 2 ^ 96 % 2 ^ 32 := by
  intro N
  have key := Poly1305BoringsslV2.GoalFin.fin_math h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat
    k0.toNat k1.toNat k2.toNat k3.toNat
    x1.toNat x2.toNat x3.toNat x4.toNat x5.toNat x6.toNat x7.toNat x8.toNat x9.toNat x10.toNat x11.toNat x12.toNat x13.toNat x14.toNat x15.toNat x16.toNat x17.toNat x18.toNat x19.toNat x20.toNat x21.toNat x22.toNat x23.toNat x24.toNat x25.toNat x26.toNat x27.toNat x28.toNat x29.toNat x30.toNat x31.toNat x32.toNat x33.toNat x34.toNat x35.toNat x36.toNat x37.toNat x38.toNat x39.toNat x40.toNat x41.toNat x42.toNat x43.toNat x44.toNat x45.toNat x46.toNat x47.toNat x48.toNat x49.toNat x50.toNat x51.toNat x52.toNat x53.toNat C
    b0 b1 b2 b3 b4 k0.isLt k1.isLt k2.isLt k3.isLt
    (by
      rw [e1]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e2]
      rw [tn_and26])
    (by
      rw [e3]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e4]
      rw [tn_and26])
    (by
      rw [e5]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e6]
      rw [tn_and26])
    (by
      rw [e7]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e8]
      rw [tn_and26])
    (by
      rw [e9]
      rw [tn_shr])
    (by
      rw [e10]
      rw [BitVec.toNat_or, show (0xfc000000#32 : BitVec 32).toNat = 0xfc000000 from rfl, Nat.or_comm]
      have := x7.isLt
      rw [show (0xfc000000 : Nat) = 2 ^ 26 * 63 from rfl]
      have h := Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt x7.toNat (show 0 < 2 ^ 26 by decide)) 63
      have e : x7.toNat = 2 ^ 26 * (x7.toNat / 2 ^ 26) + x7.toNat % 2 ^ 26 :=
        (Nat.div_add_mod _ _).symm
      rw [h]
      have : x7.toNat / 2 ^ 26 < 64 := by omega
      have e2 : (2 ^ 26 * 63 ||| x7.toNat) = (2 ^ 26 * 63 ||| x7.toNat % 2 ^ 26) := by
        refine Nat.eq_of_testBit_eq (fun i => ?_)
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul]
        by_cases c : i < 26
        · simp [c]
        · by_cases d : i < 32
          · have : Nat.testBit 63 (i - 26) = true := by
              rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one]
              exact decide_eq_true (by omega)
            simp [c, this, show 26 ≤ i by omega]
          · have : x7.toNat.testBit i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x7.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [this, c]
      exact e2)
    (by
      rw [e11]
      rw [tn_add, tn_shl]; omega)
    (by
      rw [e12]
      rw [tn_add]; omega)
    (by
      rw [e13]
      rw [tn_and26])
    (by
      rw [e14]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e15]
      rw [tn_add]; rfl)
    (by
      rw [e16]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e17]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e18]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e19]
      rw [tn_add, tn_shr]; omega)
    (by
      rw [e20]
      rw [tn_shr])
    (by
      rw [e21]
      rw [tn_asr31])
    (by
      rw [e22]
      rw [BitVec.toNat_sub, show (1#32 : BitVec 32).toNat = 1 from rfl]
      have := x20.isLt
      omega)
    (by
      rw [e23]
      rw [tn_and])
    (by
      rw [e24]
      rw [tn_and])
    (by
      rw [e25]
      rw [tn_and26])
    (by
      rw [e26]
      rw [tn_and])
    (by
      rw [e27]
      rw [tn_and])
    (by
      rw [e28]
      rw [tn_and])
    (by
      rw [e29]
      rw [tn_and])
    (by
      rw [e30]
      rw [tn_and])
    (by
      rw [e31]
      rw [tn_and])
    (by
      rw [e32]
      rw [tn_or, Nat.pow_zero, Nat.mul_one])
    (by
      rw [e33]
      rw [tn_or, Nat.pow_zero, Nat.mul_one])
    (by
      rw [e34]
      rw [tn_and])
    (by
      rw [e35]
      rw [tn_or, Nat.pow_zero, Nat.mul_one])
    (by
      rw [e36]
      rw [tn_shr])
    (by
      rw [e37]
      rw [tn_or, Nat.pow_zero, Nat.mul_one])
    (by
      rw [e38]
      rw [tn_shr])
    (by
      rw [e39]
      rw [tn_and])
    (by
      rw [e40]
      rw [tn_or, tn_shl, Nat.mod_mod])
    (by
      rw [e41]
      rw [tn_or, tn_shl, Nat.mod_mod])
    (by
      rw [e42]
      rw [tn_or, tn_shl, Nat.mod_mod])
    (by
      rw [e43]
      rw [tn_and26])
    (by
      rw [e44]
      rw [tn_add])
    (by rw [eC, Nat.mod_eq_of_lt x40.isLt, Nat.mod_eq_of_lt k0.isLt])
    (by
      rw [e45]
      rw [BitVec.toNat_add, toNat_zx, toNat_zx])
    (by
      rw [e46]
      rw [tn_shr])
    (by
      rw [e47]
      rw [BitVec.toNat_add, BitVec.toNat_add, toNat_zx, toNat_zx]
      cases C <;> simp [Nat.add_mod])
    (by
      rw [e48]
      rw [tn_or, Nat.pow_zero, Nat.mul_one])
    (by
      rw [e49]
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow])
    (by
      rw [e50]
      rw [tn_or, tn_shl, Nat.mod_mod])
    (by
      rw [e51]
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow])
    (by
      rw [e52]
      rw [tn_add, Nat.pow_zero, Nat.mul_one])
    (by
      rw [e53]
      rw [tn_add, toNat_lo32, Nat.pow_zero, Nat.mul_one, Nat.mod_mod])
  have w : ∀ x : BitVec 64, (lo32 x).toNat = x.toNat % 2 ^ 32 := toNat_lo32
  rw [w, w, ← Nat.mod_eq_of_lt x44.isLt, ← Nat.mod_eq_of_lt x53.isLt]
  exact key

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.fin_words_q809l_oai := @Q772.Poly.fin_words_q809l_oai
