-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.width_ok
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.416617+00:00
-- url     : https://prove2.me/submissions/fae29bcd-922e-44c4-a14e-6bc85bf7e304

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR2W

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.PR RS3_RR

theorem lg_ge (n : ℕ) : 1 ≤ Nat.log 2 (n + 2) + 1 := by omega

theorem lt_pow_lg (n : ℕ) : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem lg_le (n : ℕ) : Nat.log 2 (n + 2) + 1 ≤ n + 2 := by
  have h1 := Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have h2 : Nat.log 2 (n + 2) < 2 ^ Nat.log 2 (n + 2) := Nat.lt_two_pow_self
  omega

theorem key (M d G k b : ℕ) (hb : M + d + G + k + 1 ≤ b) (n : ℕ) :
    M * (n + 2) ^ d * 2 ^ (G * (Nat.log 2 (n + 2) + 1)) < 2 ^ (wordWidth b n - k) := by
  set l := Nat.log 2 (n + 2) + 1 with hl
  have hl1 : 1 ≤ l := lg_ge n
  have hx : (n + 2) ^ d ≤ 2 ^ (l * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (lt_pow_lg n).le d
  have hM : M < 2 ^ M := Nat.lt_two_pow_self
  have hw : wordWidth b n = b * l := rfl
  have hex : M + l * d + G * l ≤ b * l - k := by
    have h1 : (M + d + G + k + 1) * l ≤ b * l := Nat.mul_le_mul_right _ hb
    have h2 : M ≤ M * l := Nat.le_mul_of_pos_right M hl1
    have h3 : k ≤ k * l := Nat.le_mul_of_pos_right k hl1
    have h4 : (M + d + G + k + 1) * l = M * l + l * d + G * l + k * l + l := by ring
    omega
  rw [hw]
  calc M * (n + 2) ^ d * 2 ^ (G * l) ≤ M * 2 ^ (l * d) * 2 ^ (G * l) := by gcongr
    _ < 2 ^ M * 2 ^ (l * d) * 2 ^ (G * l) := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        exact Nat.mul_lt_mul_of_pos_right hM (by positivity)
    _ = 2 ^ (M + l * d + G * l) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (b * l - k) := Nat.pow_le_pow_right (by norm_num) hex

theorem key0 (M d k b : ℕ) (hb : M + d + k + 1 ≤ b) (n : ℕ) :
    M * (n + 2) ^ d < 2 ^ (wordWidth b n - k) := by
  have := key M d 0 k b (by omega) n
  simpa using this

theorem rootP_le (n u v : ℕ) : RecoveryStorage3SUM.Variant.rootP n u v ≤ n ^ u :=
  Nat.findGreatest_le _

theorem npow_le (n u : ℕ) : n ^ u ≤ (n + 2) ^ u := Nat.pow_le_pow_left (by omega) u

theorem Rp_le (cfg : VCfg) (n : ℕ) :
    4 * cfg.Rp n + 2 ≤ (n + 2) ^ (3 * cfg.c + 2 * cfg.a + 6) := by
  have h1 := rootP_le n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c)
  have h2 := npow_le n (3 * cfg.c + 2 * cfg.a)
  have h3 : RecoveryStorage3SUM.Variant.lg n ^ 3 ≤ (n + 2) ^ 3 :=
    Nat.pow_le_pow_left (lg_le n) 3
  have h4 : cfg.Rp n ≤ (n + 2) ^ (3 * cfg.c + 2 * cfg.a) * (n + 2) ^ 3 := by
    unfold RecoveryStorage3SUM.Variant.Cfg.Rp
    exact Nat.mul_le_mul (h1.trans h2) h3
  have h5 : 8 ≤ (n + 2) ^ 3 := by
    have : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    simpa using this
  have h6 : (n + 2) ^ (3 * cfg.c + 2 * cfg.a + 6) =
      (n + 2) ^ (3 * cfg.c + 2 * cfg.a) * (n + 2) ^ 3 * (n + 2) ^ 3 := by
    rw [← pow_add, ← pow_add]
  rw [h6]
  have h7 : 1 ≤ (n + 2) ^ (3 * cfg.c + 2 * cfg.a) * (n + 2) ^ 3 := Nat.one_le_iff_ne_zero.mpr
    (by positivity)
  nlinarith

theorem log_Rp_le (cfg : VCfg) (n : ℕ) :
    Nat.log 2 (4 * cfg.Rp n + 2) < (3 * cfg.c + 2 * cfg.a + 6) * (Nat.log 2 (n + 2) + 1) := by
  apply Nat.log_lt_of_lt_pow (by omega)
  calc 4 * cfg.Rp n + 2 ≤ (n + 2) ^ (3 * cfg.c + 2 * cfg.a + 6) := Rp_le cfg n
    _ < (2 ^ (Nat.log 2 (n + 2) + 1)) ^ (3 * cfg.c + 2 * cfg.a + 6) :=
        Nat.pow_lt_pow_left (lt_pow_lg n) (by omega)
    _ = _ := by rw [← pow_mul, mul_comm]

/-- `gx ≤ G * lg` with `G` independent of `n`. -/
def Gc (cfg : VCfg) {D : ℕ} (Gd : Guest D) : ℕ :=
  Gd.bg * (3 * cfg.c + 2 * cfg.a + 7) + Nat.log 2 (opBound Gd.P) + 4

theorem gx_le (cfg : VCfg) {D : ℕ} (Gd : Guest D) (n : ℕ) :
    gx cfg Gd n ≤ Gc cfg Gd * (Nat.log 2 (n + 2) + 1) := by
  have h := log_Rp_le cfg n
  have hl := lg_ge n
  unfold gx Gc wordWidth
  set l := Nat.log 2 (n + 2) + 1
  set q := Nat.log 2 (4 * cfg.Rp n + 2)
  set o := Nat.log 2 (opBound Gd.P)
  have h1 : Gd.bg * (q + 1) ≤ Gd.bg * ((3 * cfg.c + 2 * cfg.a + 7) * l) := by
    apply Nat.mul_le_mul_left
    have : (3 * cfg.c + 2 * cfg.a + 7) * l = (3 * cfg.c + 2 * cfg.a + 6) * l + l := by ring
    omega
  have h2 : o + 4 ≤ (o + 4) * l := Nat.le_mul_of_pos_right _ hl
  calc Gd.bg * (q + 1) + o + 4 ≤ Gd.bg * ((3 * cfg.c + 2 * cfg.a + 7) * l) + (o + 4) * l := by
        omega
    _ = (Gd.bg * (3 * cfg.c + 2 * cfg.a + 7) + o + 4) * l := by ring

theorem JKL_le (cfg : VCfg) (n : ℕ) :
    2 * cfg.J n * cfg.K n * cfg.L n + 2 ≤ (12 * cfg.cJ * cfg.cK + 2) * (n + 2) ^ (cfg.c + 4) := by
  have hl := lg_le n
  have hr : max 1 (RecoveryStorage3SUM.Variant.rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) ≤
      (n + 2) ^ cfg.c := by
    apply max_le (Nat.one_le_iff_ne_zero.mpr (by positivity))
    calc _ ≤ n ^ (cfg.c - 2 * cfg.a) := rootP_le _ _ _
      _ ≤ (n + 2) ^ (cfg.c - 2 * cfg.a) := npow_le _ _
      _ ≤ (n + 2) ^ cfg.c := Nat.pow_le_pow_right (by omega) (by omega)
  have ht : cfg.tau n ≤ (n + 2) ^ cfg.c * (n + 2) ^ 2 := by
    unfold RecoveryStorage3SUM.Variant.Cfg.tau
    exact Nat.mul_le_mul hr (Nat.pow_le_pow_left hl 2)
  have hJ : cfg.J n ≤ cfg.cJ * (n + 2) := Nat.mul_le_mul_left _ hl
  have hK : cfg.K n ≤ cfg.cK * (n + 2) := Nat.mul_le_mul_left _ hl
  have hL : cfg.L n ≤ 6 * ((n + 2) ^ cfg.c * (n + 2) ^ 2) := Nat.mul_le_mul_left _ ht
  have hP : 1 ≤ (n + 2) ^ (cfg.c + 4) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : (n + 2) ^ (cfg.c + 4) = (n + 2) ^ cfg.c * (n + 2) ^ 2 * (n + 2) * (n + 2) := by
    rw [show cfg.c + 4 = cfg.c + 2 + 1 + 1 by ring, pow_succ, pow_succ, pow_add]
  have h1 : 2 * cfg.J n * cfg.K n * cfg.L n ≤
      2 * (cfg.cJ * (n + 2)) * (cfg.cK * (n + 2)) * (6 * ((n + 2) ^ cfg.c * (n + 2) ^ 2)) := by
    gcongr
  have h2 : 2 * (cfg.cJ * (n + 2)) * (cfg.cK * (n + 2)) * (6 * ((n + 2) ^ cfg.c * (n + 2) ^ 2)) =
      12 * cfg.cJ * cfg.cK * (n + 2) ^ (cfg.c + 4) := by rw [he]; ring
  rw [add_mul]; omega

theorem Win_of (w Q m n : ℕ) (h : (132 + 32 * Q + 32 * m) * (n + 2) ^ 10 < 2 ^ (w - 1)) :
    Win w (Q * (n + 2) ^ 10 + m) := by
  unfold Win
  have hP : 1 ≤ (n + 2) ^ 10 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have : 100 + 32 * (Q * (n + 2) ^ 10 + m) + 32 ≤ (132 + 32 * Q + 32 * m) * (n + 2) ^ 10 := by
    nlinarith
  omega

end RS3_PR2W

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.PR RS3_RR RS3_PR2W in
theorem solution (cfg : VCfg) (H kp : ℕ) {D : ℕ} (Gd : Guest D) :
    ∃ b₁, ∀ b, b₁ ≤ b → ∀ n, WidthOK cfg H kp Gd b n := by
  set G := Gc cfg Gd
  set Q := (cfg.cJ + cfg.cK + cfg.cA + 12) ^ 4
  set dR := 3 * cfg.c + 2 * cfg.a + 6
  set M6 := 12 * cfg.cJ * cfg.cK + 2
  set M7 := (⌈Gd.C⌉₊ + 1) ^ 2
  refine ⟨16 + (2 * G + 2) + (8 * H + kp + 3) + ((132 + 32 * Q + 32 * Gd.P.length) + 10 + 2) +
    (1 + (4 * cfg.c + 4) + 3) + (M6 + (cfg.c + 4) + G + 4) + (M7 + dR * (2 * Gd.e + 4) + 4),
    fun b hb n => ?_⟩
  have hl := lg_ge n
  have hw : wordWidth b n = b * (Nat.log 2 (n + 2) + 1) := rfl
  have hgx : gx cfg Gd n ≤ G * (Nat.log 2 (n + 2) + 1) := gx_le cfg Gd n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw]; nlinarith
  · have := key0 (8 * H) kp 2 b (by omega) n; simpa [mul_assoc] using this
  · unfold bigI
    have := key0 (132 + 32 * Q + 32 * Gd.P.length) 10 1 b (by omega) n
    exact Win_of _ _ _ _ this
  · have := key0 1 (4 * cfg.c + 4) 2 b (by omega) n; simpa using this
  · rw [hw]
    have h1 : (2 * G + 2) * (Nat.log 2 (n + 2) + 1) ≤ b * (Nat.log 2 (n + 2) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * G + 2) * (Nat.log 2 (n + 2) + 1) =
      2 * (G * (Nat.log 2 (n + 2) + 1)) + 2 * (Nat.log 2 (n + 2) + 1) := by ring
    omega
  · have h1 := key M6 (cfg.c + 4) G 3 b (by omega) n
    have h2 := JKL_le cfg n
    have h3 : 2 ^ gx cfg Gd n ≤ 2 ^ (G * (Nat.log 2 (n + 2) + 1)) :=
      Nat.pow_le_pow_right (by norm_num) hgx
    calc (2 * cfg.J n * cfg.K n * cfg.L n + 2) * 2 ^ gx cfg Gd n
        ≤ (M6 * (n + 2) ^ (cfg.c + 4)) * 2 ^ (G * (Nat.log 2 (n + 2) + 1)) := Nat.mul_le_mul h2 h3
      _ ≤ _ := h1.le
  · have h1 := key0 M7 (dR * (2 * Gd.e + 4)) 3 b (by omega) n
    have h2 : (4 * cfg.Rp n + 2) ^ (2 * Gd.e + 4) ≤ (n + 2) ^ (dR * (2 * Gd.e + 4)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Rp_le cfg n) _
    calc M7 * (4 * cfg.Rp n + 2) ^ (2 * Gd.e + 4) ≤ M7 * (n + 2) ^ (dR * (2 * Gd.e + 4)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ _ := h1.le
